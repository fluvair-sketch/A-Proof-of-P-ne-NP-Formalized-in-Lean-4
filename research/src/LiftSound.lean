import LiftData

/-! The fresh selectors start past the old formula's entire variable
range. The last clause has no effect on satisfaction, regardless of its
third literal or of any later extension of the certificate. -/
namespace BarrierRoundTrip.Lift
open Complexity Complexity.SAT

private theorem shifted (p s : W) (i : ℕ) :
    Assignment.get (p ++ s) (p.length+i) = Assignment.get s i := by
  rw [Assignment.get,Assignment.get,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem positive (w : W) (j : ℕ) :
    Clause.eval w (unitClause j) = Assignment.get w j := by
  cases h : Assignment.get w j <;> simp [unitClause,Clause.eval,Lit.eval,h]

private theorem tautology (w : W) (j : ℕ) :
    Clause.eval w [⟨true,0⟩,⟨false,0⟩,⟨true,j⟩] = true := by
  cases h : Assignment.get w 0 <;> simp [Clause.eval,Lit.eval,h]

private theorem extra_eval (l : ℕ) (p s : W) (len : p.length = offset l) :
    CNF.eval (p ++ s) (extra l) = CNF.eval s PanelFormula.formula := by
  change CNF.eval (p ++ s) (extra l) =
    CNF.eval s [unitClause 0,unitClause 2,unitClause 6]
  simp only [extra,CNF.eval_cons,CNF.eval_nil,positive,tautology,Bool.and_true]
  have first : Assignment.get (p ++ s) p.length = Assignment.get s 0 := shifted p s 0
  rw [← len,first,shifted p s 2,shifted p s 6]

private theorem extra_bound (l : ℕ) : offset l + 8 ≤ (extra l).encode.length := by
  simp only [CNF.length_encode,extra,unitClause,Clause.length_encode,List.foldr_cons,
    List.foldr_nil,Lit.encodeRaw_length]
  omega

private theorem preserves_syntax (φ : CNF) (k : φ.Is3CNF) : (padded φ).Is3CNF := by
  intro c mem
  rcases List.mem_append.mp mem with old | added
  · exact k c old
  · simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at added
    rcases added with rfl | rfl | rfl | rfl <;> rfl

theorem prefix_family (φ : CNF) (h : φ.encode ∈ ThreeSAT.language) :
    ∃ p : W, p.length = offset φ.encode.length ∧ ∀ x : Bool × Bool × Bool,
      PNP.PrefixLanguage.Live (padded φ).encode (p ++ PanelFormula.candidate x) ↔
        x=(false,false,false) := by
  obtain ⟨w,cert⟩ := (ThreeSAT.mem_language_iff_witness _).mp h
  have length := ThreeSAT.witness_length_le _ _ cert
  obtain ⟨⟨ψ,code,_,eval⟩,syntaxOK⟩ := cert
  have same : φ = ψ := CNF.encode_injective code
  subst ψ
  let p := w ++ List.replicate (offset φ.encode.length - w.length) false
  have len : p.length = offset φ.encode.length := by
    unfold p
    rw [List.length_append,List.length_replicate]
    unfold offset
    omega
  have extends_old (s : W) : CNF.eval (p ++ s) φ = true := by
    have bound := CNF.maxVar_le_encode_length φ
    have room : φ.maxVar < p.length := by rw [len,offset];omega
    rw [← CNF.eval_take _ _ p.length room,List.take_left]
    exact (CNF.eval_append_replicate_false w _ φ).trans eval
  refine ⟨p,len,fun x => ?_⟩
  constructor
  · rintro ⟨v,⟨⟨g,eq,_,ok⟩,_⟩,tail,rfl⟩
    have same : padded φ = g := CNF.encode_injective eq
    subst g
    rw [List.append_assoc,padded,CNF.eval_append,Bool.and_eq_true] at ok
    exact PanelFormula.eval_forced x tail ((extra_eval _ p _ len).symm.trans ok.2)
  · rintro rfl
    let a := PanelFormula.candidate (false,false,false)
    refine ⟨p ++ a,⟨⟨padded φ,rfl,?_,?_⟩,?_⟩,List.prefix_rfl⟩
    · have large := extra_bound φ.encode.length
      rw [List.length_append,len,show a.length = 8 from rfl,padded,
        CNF.encode_append,List.length_append]
      omega
    · rw [padded,CNF.eval_append,extends_old,extra_eval _ p a len]
      rfl
    · exact (ThreeSAT.Syntax.encode_mem_language_iff _).mpr
        (preserves_syntax φ ((ThreeSAT.Syntax.encode_mem_language_iff _).mp syntaxOK))

theorem back_to_sat (φ : CNF) (k : φ.Is3CNF)
    (h : PNP.PrefixLanguage.Live (padded φ).encode []) :
    φ.encode ∈ ThreeSAT.language := by
  obtain ⟨w,⟨⟨g,code,_,ok⟩,_⟩,_⟩ := h
  have same : padded φ = g := CNF.encode_injective code
  subst g
  rw [padded,CNF.eval_append,Bool.and_eq_true] at ok
  exact (ThreeSAT.encode_mem_language_iff _).mpr ⟨k,w,ok.1⟩

end BarrierRoundTrip.Lift

#print axioms BarrierRoundTrip.Lift.prefix_family
#print axioms BarrierRoundTrip.Lift.back_to_sat

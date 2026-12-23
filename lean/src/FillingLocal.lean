import FillingPair

/-! In exact 3-CNF every missing face contains a missing edge or
square. Take one clause that forces the first corner's deleted
bit and keep only the at most two other names in that clause. -/
namespace KnotRoundTrip.Next.Filling
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space unit corner cube pick draw)
open Offset (set erase here there)
open scoped Classical
noncomputable section
variable {p q : Space} {a b c : TotalAssignment} {d : Bool} {φ : CNF} {i j k : ℕ}

def thin (j i k : ℕ) (a b : TotalAssignment) :=
  ∀ n, n≠j → n≠i → n≠k → a n=b n
theorem local_clause {c : Clause} (h : c.length=3) (v : ∃ l∈c, Lit.var l=j) :
    ∃ y∈c, ∃ z∈c, ∀ l∈c, Lit.var l=j ∨ l.var=y.var ∨ l.var=z.var := by
  rcases c with _|⟨t,_|⟨u,_|⟨w,c⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  obtain rfl : c=[] := List.length_eq_zero_iff.mp (by simpa using h)
  obtain ⟨l,g,rfl⟩ := v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl
  · exact ⟨u,by simp,w,by simp,by simp⟩
  · exact ⟨t,by simp,w,by simp,by simp⟩
  exact ⟨t,by simp,u,by simp,by simp⟩
theorem switch_clause (h : available φ j a false) (p : ¬available φ j a true)
    (l : j<width φ) :
    ∃ t∈φ, (∃ v∈t, Lit.var v=j) ∧ Clause.evalTotal (put j true a) t=false := by
  have fail : ¬∀ t∈φ, Clause.evalTotal (put j true a) t=true := by
    intro q
    refine p ⟨fun i e => ?_,List.all_eq_true.mpr q⟩
    have u := h.1 i e
    have r : i≠j := by omega
    rw [off _ _ r];rwa [off _ _ r] at u
  push Not at fail
  obtain ⟨t,l,f⟩ := fail
  refine ⟨t,l,?_,Bool.eq_false_iff.mpr f⟩
  by_contra! no
  apply f
  refine Eq.trans ?_ (List.all_eq_true.mp h.2 _ l)
  exact Clause.evalTotal_eq_of_agree_internal _ (fun x r => by rw [off _ _ (no x r),off _ _ (no x r)])

theorem localize (h : φ.Is3CNF) (t : absent φ j p) :
    ∃ a b i k, i<width φ ∧ k<width φ ∧
      corner p a ∧ corner p b ∧ thin j i k a b ∧ oppositeAt φ j a b := by
  obtain ⟨a,b,x,y,g⟩ := inside t
  have n := in_range (φ:=φ) (j:=j) ⟨_,t⟩
  obtain ⟨C,l,v,f⟩ := switch_clause g.1.1 g.1.2 n
  obtain ⟨A,e,B,m,u⟩ := local_clause (h _ l) v
  have r (q : Lit) (b : q∈C) : q.var<width φ := Nat.lt_succ_of_le
    (((Clause.var_le_maxVar b).trans (CNF.clause_maxVar_le_maxVar l)).trans (CNF.maxVar_le_encode_length _))
  let z := fun i => if i=A.var ∨ i=B.var then a i else b i
  have w : corner p z := by
    intro i;unfold z;split
    · exact x i
    exact y i
  have k : ¬available φ j z true := by
    intro s
    have o : Clause.evalTotal (put j true z) C=Clause.evalTotal (put j true a) C := by
      apply Clause.evalTotal_eq_of_agree_internal
      intro l t
      by_cases b : l.var=j
      · rw [b,bit,bit]
      rw [off _ _ b,off _ _ b]
      exact ite_eq_left ((u _ t).resolve_left b)
    exact Bool.false_ne_true (f.symm.trans (o.symm.trans (List.all_eq_true.mp s.2 _ l)))
  obtain ⟨d,q⟩ := t.1.2.2 _ w
  have a0 : available φ j z false := by
    cases d
    · exact q
    exact (k q).elim
  exact ⟨z,b,A.var,B.var,r _ e,r _ m,w,y,fun _ _ a b => ite_eq_right (not_or.mpr ⟨a,b⟩),
    ⟨a0,k⟩,g.2.1,fun _ c => t.1.2.2 _ (actual t.1 w y c)⟩

theorem small (h : φ.Is3CNF) :
    differs φ j ↔ ∃ a b i k, i<width φ ∧ k<width φ ∧ thin j i k a b ∧ oppositeAt φ j a b := by
  constructor
  · rintro ⟨p,t⟩
    obtain ⟨a,b,i,k,l,m,_,_,v,u⟩ := localize h t
    exact ⟨_,_,_,_,l,m,v,u⟩
  rintro ⟨_,_,_,_,_,_,_,v⟩
  exact ⟨_,missing v⟩
end
end KnotRoundTrip.Next.Filling

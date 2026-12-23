import OwnCubeOriginGuard

/-! The same formula has two experiments. Before the final
control bit, a rejected partial comparison can be rescued exactly
by a satisfying assignment of the source formula. Appending one
false bit removes that option. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Complexity.SAT BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open Pairs (Input)
namespace IndexSAT.Switch
variable {p : Bits} {n : ℕ} (P : Pairs p n) (x y : Input n) {φ : CNF}

theorem trim {w : Bits} (syntaxOK : φ.Is3CNF) (ok : CNF.eval w φ=true) :
    ThreeSAT.Witness φ.encode (w.take (φ.encode.length+1)) := by
  refine ⟨⟨φ,rfl,by rw [List.length_take];omega,?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr syntaxOK⟩
  rw [←CNF.evalTotal_get_internal] at ok ⊢
  refine Eq.trans (b:=CNF.evalTotal (Assignment.get w) φ) ?_ ok
  apply CNF.evalTotal_eq_of_agree_internal
  intro c hc l hl
  have bound : l.var<φ.encode.length+1 := Nat.lt_succ_of_le (((Clause.var_le_maxVar hl).trans
    (CNF.clause_maxVar_le_maxVar hc)).trans (CNF.maxVar_le_encode_length _))
  rw [Assignment.get,Assignment.get,List.getElem?_take_of_lt bound]

theorem extendible {w z : Bits} (syntaxOK : φ.Is3CNF) (size : w.length≤φ.encode.length+1)
    (early : w <+: z) (ok : CNF.eval z φ=true) : Live φ.encode w := by
  refine ⟨_,trim syntaxOK ok,?_⟩
  rw [List.prefix_iff_eq_take,List.take_take,min_eq_left size]
  exact List.prefix_iff_eq_take.mp early

theorem activated (φ : CNF) :
    (∃ w : Bits, CNF.eval w (Guard.out φ)=true ∧ Assignment.get w 0=true) ↔ φ.Satisfiable := by
  rw [←Guard.gate]
  constructor
  · rintro ⟨w,ok,on⟩
    refine ⟨_,trim (Guard.legal φ) ok,?_⟩
    rw [Assignment.get,List.getElem?_take_of_lt (Nat.succ_pos _)]
    exact on
  rintro ⟨w,⟨⟨ψ,e,_,a⟩,_⟩,yes⟩
  have same := CNF.encode_injective e
  subst ψ
  exact ⟨w,a,yes⟩

theorem at_cut (w : Bits) (k : ℕ) : Assignment.get (w.drop k) 0=Assignment.get w k := by
  simp [Assignment.get,List.getElem?_drop]

theorem full_size : (tape P x++check y).length=key p n := by
  rw [List.length_append,size,len,key]

theorem active (sat : φ.Satisfiable) :
    Live (board P φ).encode (tape P x++check y) := by
  obtain ⟨w,ok,bit⟩ := (activated φ).mpr sat
  have e := full_size P x y
  refine extendible (z:=(tape P x++check y)++w) (legal P φ)
    (e.trans_le ((enough P φ).trans (Nat.le_succ _))) ⟨w,rfl⟩ ?_
  rw [List.append_assoc,holds,←at_cut,←List.append_assoc,
    List.drop_left' e]
  exact ⟨.inr bit,ok⟩

theorem disabled (shape : φ.Is3CNF) (z : Bits) (small : z.length≤n+n)
    (live : Live (formula P).encode (tape P x++z)) :
    Live (board P φ).encode (tape P x++z) := by
  have bound : (tape P x++z).length≤key p n := by
    rw [List.length_append,size,key];omega
  have old := (valid_live P x z small).mp live
  refine extendible (legal P φ) (bound.trans ((enough P φ).trans (Nat.le_succ _)))
    (List.prefix_refl _) ?_
  rw [holds,List.drop_eq_nil_of_le bound]
  exact ⟨.inl old,Guard.empty_eval _ shape _⟩

theorem off (z : Bits) (small : z.length≤n+n)
    (live : Live (board P φ).encode (tape P x++z)) :
    Live (formula P).encode (tape P x++z) ∨ φ.Satisfiable := by
  obtain ⟨w,⟨⟨ψ,eq,_,model⟩,_⟩,rest,spelling⟩ := live
  have same := CNF.encode_injective eq
  subst ψ
  subst w
  rw [List.append_assoc,holds] at model
  rcases model with ⟨yes|yes,ok⟩
  · have eval := (valid_eval P x (z++rest)).mpr yes
    rw [←List.append_assoc] at eval
    exact .inl ((valid_live P x z small).mpr ((valid_eval P x z).mp
      (hereditary P ⟨rest,rfl⟩ eval)))
  exact .inr ((activated φ).mp ⟨_,ok,by rw [at_cut];exact yes⟩)

theorem before_last (shape : φ.Is3CNF) (t : ℕ) :
    Live (board P φ).encode (tape P x++(check y).take t) ↔
      Live (formula P).encode (tape P x++(check y).take t) ∨ φ.Satisfiable := by
  have width : ((check y).take t).length≤n+n := by rw [List.length_take,len];omega
  refine ⟨off P x _ width,?_⟩
  rintro (old|sat)
  · exact disabled P x shape _ width old
  obtain ⟨w,pass,tail,full⟩ := active P x y sat
  refine ⟨w,pass,(check y).drop t++tail,?_⟩
  rw [List.append_assoc,←List.append_assoc _ ((check y).drop t),
    List.take_append_drop,←List.append_assoc]
  exact full

theorem unsealed (shape : φ.Is3CNF) :
    Live (board P φ).encode (tape P x++check y) ↔ x=y ∨ φ.Satisfiable := by
  have eq := before_last P x y shape (n+n)
  rwa [List.take_of_length_le (len y).le,test_all] at eq
end IndexSAT.Switch

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.before_last
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.unsealed

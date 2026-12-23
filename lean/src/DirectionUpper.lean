import OneBitCut

/-! If a promise-preserving reduction labels every input by the common
first bit of all its isolated addresses, both answers have an ordinary
second-level description. No uniform procedure for testing the promise
is supplied or needed. -/
namespace BarrierRoundTrip.Shores
open Complexity
open Stars (W live vertex)
open scoped Classical
noncomputable section

def Expresses (T : Language) :=
  ∃ g ∈ FP, ∀ x, domain (g x) ∧ ∀ a, hole (g x) a → (side a = true ↔ x ∈ T)

def onSide (b : Bool) : Language := {y | ∃ a, hole y a ∧ side a = b}
def checkSide (b : Bool) : Language :=
  {t | t ∈ Stars.check ∧ side (pairSnd (pairFst t)) = b}

theorem check_fp (b : Bool) : checkSide b ∈ P := by
  have v : FPPred (fun t => t ∈ Stars.check) := exists_decisionFn_of_mem_P Stars.check_P
  have fp := side_fp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  cases b
  · exact FPPred.mem_P (v.and (fp.not.of_iff (fun t => by simp)))
  · exact FPPred.mem_P (v.and fp)

theorem side_upper (b : Bool) : onSide b ∈ SigmaP 2 := by
  have eq : onSide b = polyExistsLang Polynomial.X
      (polyForallLang (Polynomial.X+1) (checkSide b)) := by
    ext y
    simp only [onSide,hole,Set.mem_ofPred_eq,mem_polyExistsLang,mem_polyForallLang,
      Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_one,checkSide,
      Stars.check,pairFst_pair,pairSnd_pair]
    constructor
    · rintro ⟨a,⟨v,no⟩,s⟩
      exact ⟨a,Stars.bound v,fun w _ => ⟨⟨v,fun e => no ⟨w,v,e⟩⟩,s⟩⟩
    · rintro ⟨a,_,all⟩
      obtain ⟨⟨v,_⟩,s⟩ := all [] (Nat.zero_le _)
      refine ⟨a,⟨v,?_⟩,s⟩
      rintro ⟨w,_,win⟩
      have le : w.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ win.1
      have := pairFst_length_le y
      exact (all w (by rw [pair_length];omega)).1.2 win
  rw [eq]
  exact sigma_two _ _ (check_fp b)

theorem upper {T : Language} (h : Expresses T) : T ∈ SigmaP 2 ∩ PiP 2 := by
  obtain ⟨g,fp,all⟩ := h
  have eq (x : W) : (x ∈ T ↔ g x ∈ onSide true) ∧ (x ∉ T ↔ g x ∈ onSide false) := by
    obtain ⟨promise,yes⟩ := all x
    obtain ⟨a,v,no⟩ := promise.1.2.1
    have hit : hole (g x) a := ⟨v,no⟩
    refine ⟨⟨fun ok => ⟨a,hit,(yes a hit).mpr ok⟩,?_⟩,⟨?_,?_⟩⟩
    · rintro ⟨b,hb,bit⟩;exact (yes b hb).mp bit
    · intro n
      exact ⟨a,hit,Bool.eq_false_of_not_eq_true (mt (yes a hit).mp n)⟩
    · rintro ⟨b,hb,bit⟩ h
      exact Bool.false_ne_true (bit.symm.trans ((yes b hb).mpr h))
  have left : T ≤ₚ onSide true := ⟨g,fp,fun x => (eq x).1⟩
  have right : Tᶜ ≤ₚ onSide false := ⟨g,fp,fun x => (eq x).2⟩
  exact ⟨Static.backward left (side_upper true),Static.backward right (side_upper false)⟩

/-- This compiler does not have to decide which of the two sides has
a hole. Both are placed in the very same formula. -/
theorem free_family {D : Language} (hD : D ∈ NP) {m : W → ℕ} (hm : UnaryFn m)
    (pos : ∀ x, 0 < m x) (even : ∀ x, m x%2 = 0) :
    ∃ g ∈ FP, ∀ x, linked (g x) ∧ (∀ a, vertex (g x) a ↔ a.length=m x) ∧
      ∀ a, vertex (g x) a → (live (g x) a ↔ pair x a ∈ D) := by
  obtain ⟨N,q,run⟩ := AddressNormal.machine hD
  let φ := fun x => AddressNormal.program N q x (m x)
  have fp : (fun x => (φ x).encode) ∈ FP :=
    TapeCuts.free_fp N q (mem_FP_pair id_mem_FP (constFn_mem_FP [])) hm pos
  refine ⟨fun x => Static.pack (φ x) (m x),Static.pack_fp fp hm,fun x => ?_⟩
  have size : m x ≤ (φ x).encode.length := TapeCuts.address_fits _ _ _ _
  have length := Stars.fixed_length (φ x) (m x)
  refine ⟨?_,length,?_⟩
  · intro a v
    have len := (length a).mp v
    have all := Cut.read_cut (φ x) _ size (even x) a len SecondExchange.odd_k15 SecondExchange.odd_k15
    rw [Static.base_pack]
    exact ⟨(Static.valid_iff _ _ size (even x) a).mpr len,
      ((Static.full _ _ size (even x)).1 a len).2.2.1,Cut.address (φ x) _ size a len,all.2.2.2.2.2.1⟩
  · intro a v
    have len := (length a).mp v
    have h := AddressNormal.arithmetic (q:=q) run x a
    rw [len] at h
    exact (Stars.support _ _ size a len).trans h

end
end BarrierRoundTrip.Shores
#print axioms BarrierRoundTrip.Shores.side_upper
#print axioms BarrierRoundTrip.Shores.upper
#print axioms BarrierRoundTrip.Shores.free_family

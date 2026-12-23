import FWWeftEnd

/-! At a half cut, one shared list of pair parities resolves either
projection on the even fibre.  The last parity is determined by the others. -/
namespace FinalWeave.LoopXor
open CoastlineQ.Own
open PNP.Replay (Slot Run)
open PNP.Weaving (Supply)
open Paid (Vec signal)
open Mask (F mass)
open scoped Classical
noncomputable section

variable {E u n : ℕ} {U : Finset (Slot E)}

theorem sum_side (e : Fin n ≃ ↥U) (x : Vec E) :
    (∑ i, x (e i).val) = StopParity.part U x := by
  have h := Equiv.sum_comp e (fun a : ↥U => x a.val)
  rw [← Finset.attach_eq_univ,Finset.sum_attach U x] at h
  exact h

variable (a : Fin (n+1) ≃ ↥U) (b : Fin (n+1) ≃ ↥(Uᶜ))

def pair (x : Vec E) (i : Fin (n+1)) : F := x (a i).val + x (b i).val

def encode (x : Vec E) (i : Fin n) : Bool := decide (pair a b x i.castSucc ≠ 0)

theorem total (x : Vec E) : (∑ i, pair a b x i) = mass x := by
  simp only [pair,Finset.sum_add_distrib,sum_side]
  exact StopParity.whole U x

theorem restore (x y : Vec E) (hx : mass x=0) (hy : mass y=0)
    (same : encode a b x = encode a b y) :
    ∀ i, pair a b x i = pair a b y i := by
  have bits (i : Fin n) : pair a b x i.castSucc = pair a b y i.castSucc :=
    (by decide : ∀ l r : F, decide (l ≠ 0) = decide (r ≠ 0) → l=r) _ _ (congrFun same i)
  have ends := ((total a b x).trans hx).trans ((total a b y).trans hy).symm
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at ends
  have prefixEq : (∑ i : Fin n, pair a b x i.castSucc) =
      ∑ i : Fin n, pair a b y i.castSucc := Finset.sum_congr rfl (fun i _ => bits i)
  rw [prefixEq] at ends
  exact fun i => Fin.lastCases (add_left_cancel ends) bits i

theorem resolve (x y : Vec E) (hx : mass x=0) (hy : mass y=0)
    (same : encode a b x = encode a b y)
    (side : (∀ i ∈ U, x i = y i) ∨ (∀ i ∈ Uᶜ, x i = y i)) : x=y := by
  have agree (i : Fin (n+1)) : x (a i).val = y (a i).val ∧ x (b i).val = y (b i).val := by
    have e := restore a b x y hx hy same i
    unfold pair at e
    rcases side with first | second
    · have g := first _ (a i).property
      rw [g] at e
      exact ⟨g,add_left_cancel e⟩
    have g := second _ (b i).property
    rw [g] at e
    exact ⟨add_right_cancel e,g⟩
  funext j
  by_cases mem : j ∈ U
  · have v := (agree (a.symm ⟨j,mem⟩)).1
    rwa [a.apply_symm_apply] at v
  have v := (agree (b.symm ⟨j,Finset.mem_compl.mpr mem⟩)).2
  rwa [b.apply_symm_apply] at v

theorem attain (pos : 0<u) (s : Supply) (r : Run (3*u))
    (U : Finset (Slot (3*u))) (h : U.card=2^(3*u)/2) :
    let w := Allocate.allocate s r Uᶜ
    ∃ tag : Paid.Vec (3*u) → Fin (2^(3*u)/2-1) → Bool,
      ∀ x y, Mask.mass x=0 → Mask.mass y=0 → tag x=tag y →
        Weft.collision w.toBook x y → x=y := by
  intro w
  have twice : 2^(3*u) = 2^(3*u-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 3*u)]
  have big : 0 < 2^(3*u-1) := Nat.two_pow_pos _
  let a : Fin (2^(3*u)/2-1+1) ≃ ↥U := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let b : Fin (2^(3*u)/2-1+1) ≃ ↥(Uᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]; omega)
  refine ⟨encode a b,fun x y hx hy same hit => resolve a b x y hx hy same ?_⟩
  rcases hit with left | right
  · left
    intro i hi
    have e := congrFun (congrFun left (⟨0,by exact Nat.zero_lt_one⟩)) i
    change (Rank.reduce (Paid.cleared (Port.diagPiece Uᶜᶜ))).mulVec x i =
      (Rank.reduce (Paid.cleared (Port.diagPiece Uᶜᶜ))).mulVec y i at e
    rwa [compl_compl,StopParity.project U x i hi,StopParity.project U y i hi] at e
  right
  intro i hi
  have e := congrFun (congrFun right (⟨0,by exact Nat.zero_lt_one⟩)) i
  change (Rank.reduce (Paid.cleared (Port.diagPiece Uᶜ))).mulVec x i =
    (Rank.reduce (Paid.cleared (Port.diagPiece Uᶜ))).mulVec y i at e
  rwa [StopParity.project Uᶜ x i hi,StopParity.project Uᶜ y i hi] at e

end
end FinalWeave.LoopXor
#print axioms FinalWeave.LoopXor.attain

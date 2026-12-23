import ThirdNet
import ThirdSquare

/-! An exact boundary for arbitrary same-length public rivals on a
fixed static task. The least distinguishing prefix depends on the
instance and the allowed alternatives. It is independent of a
machine's motion, running time and memory. -/
namespace Elevator.Third.Depth
open Complexity
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem word_eq {x y : Bits} (len : y.length=x.length)
    (a : agrees x y (x.length+1)) : x=y := by
  apply List.ext_getElem len.symm
  intro i hx hy
  have e := a (i+1) (Nat.succ_lt_succ hx)
  rw [tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] at e
  change Γ.ofBool x[i]=Γ.ofBool y[i] at e
  cases l : x[i] <;> cases r : y[i] <;> first | rfl | (rw [l,r] at e;contradiction)

variable (U : Bits → Prop) (L : Language) (x : Bits)
def opp (y : Bits) := U y ∧ y.length=x.length ∧ ¬(x∈L ↔ y∈L)
def resolved (d : ℕ) := ∀ y, opp U L x y → ¬agrees x y (d+1)
theorem full : resolved U L x x.length := by
  rintro y ⟨_,len,no⟩ e
  exact no (by rw [word_eq len e])

def depth := Nat.find (show ∃ d, resolved U L x d from ⟨_,full U L x⟩)

theorem size : depth U L x≤x.length := Nat.find_min' _ (full U L x)

theorem criterion (d : ℕ) :
    (∃ y, opp U L x y ∧ agrees x y (d+1)) ↔ d<depth U L x := by
  let ex : ∃ r, resolved U L x r := ⟨_,full U L x⟩
  constructor
  · rintro ⟨y,h,e⟩
    by_contra! small
    exact Nat.find_spec ex y h (fun i l => e _ (l.trans_le (Nat.succ_le_succ small)))
  · intro lt
    by_contra! no
    have r : resolved U L x d := fun y h => no y h
    exact not_le.mpr lt (Nat.find_min' ex r)

def reached (M : TM n) (x : Bits) (t : ℕ) := extent M x (t+1)-1
def net (M : TM n) (t : ℕ) := ∃ y, opp U L x y ∧ joint M x y t

theorem exact_limit (M : TM n) (t : ℕ) :
    net U L x M t ↔ reached M x t < depth U L x := by
  have step : reached M x t+1=extent M x (t+1) := by
    unfold reached;rw [extent];omega
  rw [←criterion,step,net]
  exact exists_congr fun y => and_congr Iff.rfl (just_after M x y t)

theorem at_gate (M : TM n) {p t : ℕ} (hit : arrival M x p t) :
    net U L x M t ↔ p < depth U L x := by
  rw [exact_limit,reached,(old_cross M x hit).2,Nat.add_sub_cancel]

theorem depth_four : depth family Circuit.closed anchor=953 := by
  have no : resolved family Circuit.closed anchor 953 := by
    rintro _ ⟨⟨b,s,rfl⟩,_,bad⟩ e
    have p := e 633 (by decide)
    have q := e 953 (by decide)
    change tape (Screen.board true (sample true)) _=tape (Screen.board b (sample s)) _ at p
    rw [bit633,bit633] at p
    rw [anchor,bit953,bit953] at q
    have u : b=true := by cases b <;> first | rfl | contradiction
    have v : s=true := by cases s <;> first | rfl | contradiction
    subst b;subst s;exact bad Iff.rfl
  have lower : 952<depth family Circuit.closed anchor := by
    apply (criterion _ _ _ _).mp
    exact ⟨later,⟨three.2.2.1,three.2.2.2.1,fun e => three.1 (e.mpr three.2.2.2.2)⟩,
      pre953 true true false⟩
  exact le_antisymm (Nat.find_min' _ no) lower

end
end Elevator.Third.Depth
#print axioms Elevator.Third.Depth.exact_limit
#print axioms Elevator.Third.Depth.at_gate
#print axioms Elevator.Third.Depth.depth_four

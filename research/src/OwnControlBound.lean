import OwnControlLang
import OwnFinishBound
import OwnAverage

/-! Negative control. The very same descriptor cylinders and
polynomial lower bounds can also be realized by languages in P.
The exponent of this family is an external fixed integer. -/
namespace CoastlineQ.Own.ControlLang
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits words words_iff)
open Cylinder
open scoped Classical
noncomputable section
variable {j t h : ℕ} (A : TM j)

def agrees (h : ℕ) (z : Bits) (f : Cfg j A.Q) := z∈R h ↔ f.output.cells 1=Γ.one

theorem same_page (pad : ℕ) {f : Cfg j A.Q}
    (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f) (halt : A.halted f)
    (ok : agrees A h (Shore.page A pad) f) :
    f.output.cells 1≠Γ.one ∧
    (Shore.page A pad).length^h<Charge.steps j (Shore.page A pad).length t := by
  obtain ⟨s,b,z,run,done,bit⟩ := Finish.coarse A pad r halt
  have no : f.output.cells 1≠Γ.one := by
    intro one
    obtain ⟨m,_,v,u,k,notOne⟩ := (page_iff h A pad).mp (ok.mpr one)
    have eq := Truth.unique u run k done
    exact notOne (eq.symm ▸ bit.mpr one)
  refine ⟨no,lt_of_not_ge (fun short => no (ok.mp ?_))⟩
  exact (page_iff h A pad).mpr ⟨s,b.trans short,z,run,done,mt bit.mp no⟩

theorem cancel {n : ℕ} (high : 3≤h) (big : 9*Charge.coef j+1≤n)
    (l : n^h<Charge.steps j n t) : n^h<(9*Charge.coef j)*t^2 := by
  have pos : 0<n := by omega
  unfold Charge.steps at l
  have ge : n<t := by
    by_contra! e
    apply Nat.not_le_of_lt l
    calc
      _ ≤ Charge.coef j*(3*n)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 9*Charge.coef j*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = n^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right pos high
  apply l.trans_le
  calc
    _ ≤ Charge.coef j*(3*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

def obligation (h n : ℕ) (z : Bits) :=
  ∀ t f, A.reachesIn t (A.initCfg z) f → A.halted f → agrees A h z f →
    f.output.cells 1≠Γ.one ∧ n^h<9*Charge.coef j*t^2

private theorem lift_set (d : ℕ) (S : ℕ → Finset Bits) (y : ℕ → Bits)
    (sizes : ∀ n, d≤n → S n⊆words n ∧ (S n).card=2^(n-d) ∧ (S n).card*2^d=(words n).card)
    (fill : ∃ N, ∀ n≥N, d≤n ∧ ∀ z∈S n, ∃ pad≥0, y pad=z)
    (law : ∀ pad n, (y pad).length=n → 9*Charge.coef j+1≤n → obligation A h n (y pad)) :
    ∃ N, ∀ n≥N, Plain.sizeSet d n (S n) ∧ ∀ z∈S n, obligation A h n z := by
  obtain ⟨B,u⟩ := fill
  refine ⟨max B (9*Charge.coef j+1),fun n l => ?_⟩
  obtain ⟨b,k⟩ := max_le_iff.mp l
  obtain ⟨v,f⟩ := u n b
  obtain ⟨sub,num,eq⟩ := sizes _ v
  refine ⟨⟨sub,Finset.card_pos.mp ((Nat.two_pow_pos _).trans_eq num.symm),eq.trans (card _)⟩,?_⟩
  intro z m
  have len := (words_iff n _).mp (sub m)
  obtain ⟨pad,_,rfl⟩ := f z m
  exact law pad n len k

theorem block_cost (high : 3≤h) :
    ∃ N, ∀ n≥N, Plain.sizeSet (overhead A) n (block A n) ∧
      ∀ z∈block A n, obligation A h n z := by
  refine lift_set A (overhead A) (block A) (Shore.page A) (fraction A) (each A 0) ?_
  rintro pad n rfl big t f r halt h
  obtain ⟨a,b⟩ := same_page A pad r halt h
  exact ⟨a,cancel high big b⟩

theorem control (h : ℕ) (high : 3≤h) :
    R h∈Complexity.P ∧ ∀ (j : ℕ) (A : TM j),
      ∃ N, ∀ n≥N, Plain.sizeSet (overhead A) n (block A n) ∧
        ∀ z∈block A n, obligation A h n z :=
  ⟨mem_P h,fun _ M => block_cost M high⟩

end
end CoastlineQ.Own.ControlLang
#print axioms CoastlineQ.Own.ControlLang.same_page
#print axioms CoastlineQ.Own.ControlLang.control

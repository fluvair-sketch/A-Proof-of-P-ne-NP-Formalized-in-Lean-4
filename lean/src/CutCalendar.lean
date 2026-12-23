import CutFrame

/-! Every address is now certified, including positions that no head
will visit. The final extra cell is provably blank at the cut. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

open Finset
def watch (u : ℕ) := insert (Writable.work (2^u))
  (((range (2^u)).image Writable.work) ∪ ((range (2^u)).image Writable.out))
def states (P : Packet) (j : ℕ) := viewMeta (frame P j)
def data (P : Packet) (j : ℕ) := viewCell (frame P j)
def project (u : ℕ) (a : Addr) := Slim.adjust u (Slim.modes u a) a
def Known (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink) :=
  m=states P t ∧ ∀ i, v i=data P t (a i)

theorem full {a : Writable} (p : addressAtMost (2^u-1) a) : a∈watch u := by
  have := Nat.two_pow_pos u
  apply mem_insert_of_mem
  cases a with
  | work j =>
    change j≤2^u-1 at p
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  | out j =>
    change j≤2^u-1 at p
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
theorem live (u : ℕ) (a : Addr) (i : Fin 2) : project u a i∈watch u := by
  simp only [project,Slim.adjust,Slim.slot,Slim.modes,decide_eq_true_eq]
  split
  · next h => exact full h
  exact mem_insert_self _ _
theorem values (p : Limited P B) (e : B+t<2^u) (a : Addr) (i : Fin 2) :
    data P t (project u a i)=data P t (a i) := by
  simp only [project,Slim.adjust,Slim.slot,Slim.modes,decide_eq_true_eq]
  split
  · rfl
  next h =>
    have j : B+t≤Verdict.num (a i) := by
      cases v : a i <;> rw [v] at h <;> simp only [addressAtMost,Verdict.num] at h ⊢ <;> omega
    exact (outside p _ _ e.le).trans (outside p _ _ j).symm

theorem calendar (P : Packet) (u : ℕ) : ∃ E, Calendar (2^u) (watch u) (data P) E := by
  apply Early.calendar
  intro j _
  let g := states P j
  have h : changes (watch u) (data P) j ⊆ {Writable.work g.workHead,Writable.out g.outHead} := by
    intro a l
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact changedHead P j a (mem_filter.mp l).2
  refine (card_le_card h).trans ?_
  exact (card_insert_le _ _).trans (by simp)

theorem small (p : Limited P B) (e : B<2^u) :
    Small (u+1) (2^u) (watch u) (states P) := by
  have pos := Nat.two_pow_pos u
  refine ⟨by rw [Nat.pow_succ];omega,?_,?_,?_⟩
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)) _)
    rw [card_range];omega
  · intro j l
    obtain ⟨_,a,b,c⟩ := fields P p.1 j
    rw [Nat.pow_succ]
    exact ⟨by unfold states;omega,by unfold states;omega,by unfold states;omega⟩
  intro a h
  rw [watch,mem_insert,mem_union] at h
  rw [Nat.pow_succ]
  rcases h with rfl|x|x
  · change 2^u≤2^u*2-1;omega
  all_goals
    obtain ⟨j,l,rfl⟩ := mem_image.mp x
    have := mem_range.mp l
    change j≤2^u*2-1;omega

end
end KnotRoundTrip.Next.Shore.Cut

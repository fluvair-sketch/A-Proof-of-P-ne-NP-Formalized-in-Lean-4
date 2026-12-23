import ForkAll
import SeamTravel

/-! On any finite set of active keys there are independently
three possible vertices per key. The induced cubical set is the
product of the two joined intervals, and contracts equivariantly. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}
variable {R : Paint} {w o : Γ} {b : Bool} {i : Key}

open unitInterval
variable {L : Type} {f : L → Key} {e : L → Option Bool}
def chooseAt (f : L → Key) (e : L → Option Bool) : Paint :=
  fun i b => ∃ x, f x=i ∧ e x=some b

theorem custom (j : Function.Injective f) : compatible (chooseAt f e) := by
  rintro k ⟨x,a,d⟩ ⟨y,b,u⟩
  have t := j (a.trans b.symm)
  subst y
  rw [d] at u;cases u

theorem independently (h : real D pad) (j : Function.Injective f)
    (l : ∀ x, active (pack D pad) (f x)) :
    ∃ G : (L → Option Bool) → RawCircuit, Function.Injective G ∧
    ∀ e, complete (pack D pad) (G e) ∧
      (page D pad).length^3<(G e).encode.length ∧ (G e).encode.length≤cost (pack D pad) ∧
      ∀ x b, yes (pack D pad) (rule D) (G e) (f x) b ↔ e x=some b := by
  have q (e : L → Option Bool) : available (pack D pad) (chooseAt f e) :=
    fun _ _ => custom j _
  choose G w z c g r using fun e => (original h _).mp (q e)
  have p (e : L → Option Bool) (x : L) (b : Bool) :
      yes (pack D pad) (rule D) (G e) (f x) b ↔ e x=some b := by
    rw [r e (f x) (l x) b]
    constructor
    · rintro ⟨y,u,k⟩
      exact (congrArg e (j u)).symm.trans k
    exact fun k => ⟨x,rfl,k⟩
  refine ⟨G,?_,fun e => ⟨(checked D pad _).mpr (g e),z e,c e,p e⟩⟩
  intro a d eq
  funext x
  have u (b : Bool) : a x=some b ↔ d x=some b := by
    rw [←p,←p,eq]
  cases e : a x with
  | none =>
    cases q : d x with
    | none => rfl
    | some b => exact e.symm.trans ((u b).mpr q)
  | some b => exact ((u b).mp e).symm

theorem count [Fintype L] : Fintype.card (L → Option Bool)=3^Fintype.card L := by
  simp

abbrev Cube (L : Type) := L → Bool → ℝ
def region (L : Type) : Set (Cube L) := {x | (∀ i b, 0≤x i b ∧ x i b≤1) ∧
  ∀ i, x i false=0 ∨ x i true=0}
def shrink (x : Cube L) (t : I) : Cube L := fun i b => (1-t.val)*x i b
theorem stay {x : Cube L} (h : x∈region L) (t : I) : shrink x t∈region L := by
  have e := sub_nonneg.mpr t.2.2
  refine ⟨fun i b => ⟨mul_nonneg e (h.1 i b).1,?_⟩,?_⟩
  · exact (mul_le_of_le_one_left (h.1 i b).1 (sub_le_self _ t.2.1)).trans (h.1 i b).2
  intro i
  rcases h.2 i with v|v
  · exact .inl (by simp [shrink,v])
  exact .inr (by simp [shrink,v])

theorem cube_contracts (L : Type) : ContractibleSpace ↥(region L) := by
  have v : (0 : Cube L)∈region L := by simp [region]
  apply Seam.contracts (a:=⟨0,v⟩)
  exact ⟨fun u => shrink u.2.val u.1,by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro b
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply b).comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd))),
    fun u => stay u.2.2 u.1,fun x => by funext i b;simp [shrink],
    fun x => by funext i b;simp [shrink]⟩

def swap (d : L → Bool) (x : Cube L) : Cube L :=
  fun i b => x i (if d i then !b else b)
theorem commutes (d : L → Bool) (x : Cube L) (t : I) :
    shrink (swap d x) t=swap d (shrink x t) := rfl

end
end KnotRoundTrip.Next.Shore.Fork

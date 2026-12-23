import CalibrateHistory
import CalibrateSharp

/-! A controlled experiment, *not* a new input interface for SAT.
All seeds can be fixed before the run. A control action can depend
on the entire public board and the whole past and can modify the new
bit nonlinearly. At every round exactly the past has been observed. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

abbrev Seed (n : ℕ) := Fin n → Bool
abbrev Action := W → W → Bool
def plant (n : ℕ) (z : W) (F : Action) : Device (Seed n) W where
  view s t := (List.ofFn s).take t
  next s t := Assignment.get (List.ofFn s) t ^^ F z ((List.ofFn s).take t)
  reveals := by
    intro s r t e i p
    have a := congrArg (fun q => q.take i) e
    simp only [List.take_take,Nat.min_eq_left p.le] at a
    have b := congrArg (fun q => Assignment.get q i) e
    simp only [Assignment.get,List.getElem?_take,ite_eq_left p] at b
    rw [a];unfold Assignment.get;rw [b]

variable {n : ℕ}
theorem altered (s : Seed n) {i : ℕ} (l : i<n) :
    let k : Fin n := ⟨i,l⟩
    let b := Function.update s k (!s k)
    (List.ofFn b).take i=(List.ofFn s).take i ∧
    Assignment.get (List.ofFn b) i= !Assignment.get (List.ofFn s) i := by
  constructor
  · refine List.ext_getElem (by simp) ?_
    intro j _ h
    have m : j < i := by simp at h;omega
    simp only [List.getElem_take,List.getElem_ofFn]
    apply Function.update_of_ne
    exact fun e => m.ne (congrArg Fin.val e)
  simp [Assignment.get,l]

theorem immutable (n : ℕ) (z : W) (F : Action) : fresh (plant n z F) n := by
  intro s i l
  obtain ⟨u,v⟩ := altered s l
  refine ⟨Function.update s ⟨i,l⟩ (!s ⟨i,l⟩),u,?_⟩
  simp only [plant,u,v]
  cases Assignment.get (List.ofFn s) i <;> cases F z ((List.ofFn s).take i) <;> decide

theorem exhaust (s : Seed n) (z : W) (F : Action) (t : ℕ) (p : n≤t) :
    ¬uncertain (plant n z F) s t := by
  rintro ⟨r,e,q⟩
  have a : r=s := by
    apply List.ofFn_injective
    simpa only [plant,List.take_of_length_le (show (List.ofFn r).length≤t by simpa using p),
      List.take_of_length_le (show (List.ofFn s).length≤t by simpa using p)] using e
  exact q (a ▸ rfl)

theorem limit (n m : ℕ) :
    (∃ A : Device (Seed n) W, fresh A m) ↔ m≤n := by
  constructor
  · rintro ⟨A,h⟩
    have j : 2^m≤(2:ℕ)^n := by simpa [Seed] using all_bound A h
    exact le_of_not_gt (fun r => j.not_gt (Nat.pow_lt_pow_right (by decide) r))
  exact fun p => ⟨plant n [] (fun _ _ => false),fun _ _ l => immutable _ _ _ _ _ (l.trans_le p)⟩

def stage (z : W) (s : Bool) := if s then cold z else warm z
abbrev Rule (V : Type) := W → ℕ → V → W → Bool
variable {S V : Type}
def robust (g : W → W) (w : W) (n : ℕ) (A : Device S V) (R : Rule V) :=
  ∀ s i, i<n →
    let z := panel w
    let x := stage z (A.next s i)
    sound x (g x) (R z i (A.view s i))
def rejection (g : W → W) (w : W) (A : Device S V) (R : Rule V) (s : S) (i : ℕ) :=
  let z := panel w
  let x := cold z
  let d := R z i (A.view s i)
  A.next s i=true ∧ ThreeSAT.Witness x (Shores.payload (tag z)) ∧
    tag z∈discarded x (g x) d ∧ 3≤price x (g x) d ∧ ¬exactSecond x (g x) d

theorem unavoidable (b : ∀ y, Built y (g y)) (u : w∈SAT.language)
    {A : Device S V} {R : Rule V} (p : robust g w n A R)
    {s : S} {i : ℕ} (h : i<n) (a : A.next s i=true) (l : uncertain A s i) :
    rejection g w A R s i := by
  obtain ⟨r,e,v⟩ := l
  have f : A.next r i=false := Bool.eq_false_iff.mpr (fun m => v (m.trans a.symm))
  let z := panel w
  let x := cold z
  let d := R z i (A.view s i)
  have m : sound (warm z) (g (warm z)) d := by
    have q := p r i h
    simp only [stage,e,f,ite_false,Bool.false_eq_true] at q
    exact q
  have t := Plain.says_no (b _) ((Thread.missing (b _) _).mpr (upper w)) d m
  have hit : tag z∈discarded x (g x) d :=
    Finset.mem_filter.mpr ⟨Thread.allowed.mpr (present w).2.2.2.1.1,t,(lives b w).mpr u⟩
  have cost := (Turn.folded (d:=d) (b x)).2.2.2.1.mpr ⟨_,hit⟩
  refine ⟨a,?_,hit,cost,?_⟩
  · rw [(present w).2.2.2.2];exact (present w).2.1
  intro u
  have q := ((Plain.tight (b x) d).mpr ((Register.characterization _ _ _).mp u)).2
  exact (by decide : ¬(3:ℕ)≤1) (cost.trans_eq q)

theorem preexisting (b : ∀ y, Built y (g y)) (h : w∈SAT.language) (n : ℕ) (F : Action) (R : Rule W)
    (q : robust g w n (plant n (panel w) F) R) :
    ∃ s : Seed n,
      let a := raw (List.ofFn s) w
      a∈Elevator.Middle.original ∧ Elevator.Middle.compress a=panel w ∧
      ∀ i<n, rejection g w (plant n (panel w) F) R s i := by
  let A := plant n (panel w) F
  have u := immutable n (panel w) F
  obtain ⟨s,v⟩ := all_patterns A u (fun _ => true)
  exact ⟨s,actual _ _,indistinguishable _ _,fun i t =>
    unavoidable b h q t (congrFun v ⟨i,t⟩) (u _ _ t)⟩
end
end KnotRoundTrip.Next.Calibration

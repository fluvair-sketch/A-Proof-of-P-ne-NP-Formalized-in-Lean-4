import AllLevels
import Observations

/-! The ordinary, unconditional return for each k has one decoder and
one level for all roots, with freedom to select a terminal true panel.
The resource index is chosen AFTER k. Reversing the quantifiers is
equivalent to P = NP, even with this freedom of choice. -/
namespace BarrierRoundTrip.KernelReturn
open Complexity LivePairs FixedTests SecondExchange
open PNP.TriangleSimulation (signature)
open Weave.OddCube (Corner Filling)
open scoped Classical
noncomputable section

abbrev W := List Bool
abbrev Row := SecondExchange.Board 7
abbrev Decoder := List ℕ → Filling

private theorem read (i : Slot 7) : ∃ f ∈ FP, ∀ x (a : Row), f (wire x a) = a i := by
  cases i with
  | none => exact ⟨_,mem_FP_comp pairSnd_mem_FP pairFst_mem_FP,fun _ _ => by
      simp only [Function.comp_apply,wire,pairFst_pair,pairSnd_pair]⟩
  | some i =>
    obtain ⟨f,fp,h⟩ := read_code_fp i
    exact ⟨_,mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) fp,fun _ _ => by
      simp only [Function.comp_apply,wire,pairSnd_pair,h]⟩

def flags (l : ℕ) (q : Query) (a : Row) : Filling :=
  fun j => decide (Context.found l (packed q) (q.1,a (e j)))

/-- A single FP-computable row of flags is visible at a fixed public
level. The policy table and the candidate witnesses are not extra inputs. -/
theorem visible (l : ℕ) :
    ∃ (h : ℕ) (d : Decoder), ∀ q a, d (obs h (packed q) a) = flags l q a := by
  choose get fp ok using fun j : Corner => read (e j)
  let T := fun j : Corner => {z : W | Context.found l (pairFst z)
    (pairFst (pairFst z),get j z)}
  have easy (j : Corner) : T j ∈ P :=
    FPPred.mem_P (Context.found_fp l pairFst_mem_FP
      (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) (fp j))
  choose k cap using fun j => (test_iff _).mp (easy j)
  let H := Finset.univ.sup k
  choose d eq using fun j => (cap j).mono
    (show k j ≤ H from Finset.le_sup (f:=k) (Finset.mem_univ j))
  refine ⟨H,fun z j => d j z,fun q a => ?_⟩
  funext j
  change d j (signature H (wire (packed q) a)) = _
  rw [eq]
  apply decide_eq_decide.mpr
  change Context.found l (pairFst (wire (packed q) a))
    (pairFst (pairFst (wire (packed q) a)),get j (wire (packed q) a)) ↔ _
  rw [ok]
  simp only [wire,packed,pairFst_pair]

def Reads (k h : ℕ) (d : Decoder) := ∀ q : Query, packed q ∈ Board.language k →
  ∃ A : Panel 7, Square k q A ∧ readRows q A h d = truthRow q A

theorem each (k : ℕ) : ∃ (h : ℕ) (d : Decoder), Reads k h d := by
  obtain ⟨l,_,back⟩ := Context.amplify k
  obtain ⟨h,d,showFlags⟩ := visible l
  refine ⟨h,d,fun q hit => ?_⟩
  obtain ⟨A,sq⟩ := (Board.packed_iff k q).mp hit
  have b : Context.below k q q.2 := ⟨A,sq,Context.base_pre sq⟩
  obtain ⟨B,real,_,last⟩ := Context.terminal b
  have ok := Context.correct_last back real last
  refine ⟨B,real,?_⟩
  funext i j
  change d (obs h (packed q) (B (e i))) j =
    decide (yes (cell q B (e i) (e j)))
  rw [showFlags]
  exact decide_eq_decide.mpr ((ok _ _).trans ((real.1 _).2 _).symm)

/-- Both values now hold at every fixed level, for every yes input, on
one and the same true panel. No equality of complexity classes is assumed. -/
theorem two_readings (k : ℕ) :
    ∃ (h : ℕ) (d : Decoder), ∀ q : Query, packed q ∈ Board.language k →
      ∃ A : Panel 7, Square k q A ∧
        (∀ c, total K15Code.f (readRows q A k c) = 0) ∧
        total K15Code.f (readRows q A h d) = 1 ∧ k < h ∧
        ¬∃ D : List ℕ → List ℕ, ∀ i, obs h (packed q) (A i) =
          D (obs k (packed q) (A i)) := by
  obtain ⟨h,d,work⟩ := each k
  refine ⟨h,d,fun q hit => ?_⟩
  obtain ⟨A,sq,eq⟩ := work q hit
  have one : total K15Code.f (readRows q A h d) = 1 := by
    rw [eq];exact (spatial _ _ _ sq).1
  exact ⟨A,sq,(spatial _ _ _ sq).2,one,Observations.must_rise sq d one,
    Observations.cannot_descend sq d one⟩

theorem higher {k h : ℕ} {d : Decoder} (work : Reads k h d)
    (hit : (Board.language k).Nonempty) : k < h := by
  obtain ⟨x,hx⟩ := hit
  have ok : packed (Board.root x) ∈ Board.language k := hx.1.symm ▸ hx
  obtain ⟨A,sq,eq⟩ := work _ ok
  apply Observations.must_rise sq d
  rw [eq]
  exact (spatial _ _ _ sq).1

theorem uniform_iff :
    (∃ (h : ℕ) (d : Decoder), ∀ k, Reads k h d) ↔ P = NP := by
  constructor
  · rintro ⟨h,d,all⟩
    exact Board.missing_level (k:=h) (Set.not_nonempty_iff_eq_empty.mp
      fun hit => Nat.lt_irrefl h (higher (all h) hit))
  · intro eq
    obtain ⟨h,d,readAll⟩ := Observations.uniform_read eq
    refine ⟨h,d,fun k q hit => ?_⟩
    obtain ⟨A,sq⟩ := (Board.packed_iff k q).mp hit
    exact ⟨A,sq,Observations.exact_read (fun _ => readAll _ _)⟩

def height (k : ℕ) := Nat.find (each k)

theorem threshold (k : ℕ) :
    k < height k ↔ (Board.language k).Nonempty := by
  constructor
  · intro high
    by_contra no
    have zero : ∃ d, Reads k 0 d := by
      refine ⟨fun _ _ => false,fun q hit => (no ⟨_,hit⟩).elim⟩
    exact (Nat.not_lt_of_ge ((Nat.find_min' (each k) zero).trans (Nat.zero_le k))) high
  · intro hit
    obtain ⟨d,work⟩ := Nat.find_spec (each k)
    exact higher work hit

theorem fixed_iff : (∃ k, height k ≤ k) ↔ P = NP := by
  rw [← not_iff_not,not_exists]
  simp_rw [not_le,threshold]
  exact Board.survival

theorem strict_iff : (∀ k, k < height k) ↔ P ≠ NP := by
  simp_rw [threshold]
  exact Board.survival

end
end BarrierRoundTrip.KernelReturn

#print axioms BarrierRoundTrip.KernelReturn.each
#print axioms BarrierRoundTrip.KernelReturn.two_readings
#print axioms BarrierRoundTrip.KernelReturn.uniform_iff
#print axioms BarrierRoundTrip.KernelReturn.threshold
#print axioms BarrierRoundTrip.KernelReturn.fixed_iff
#print axioms BarrierRoundTrip.KernelReturn.strict_iff

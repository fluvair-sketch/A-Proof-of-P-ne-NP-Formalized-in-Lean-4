import OwnEarly
import OwnSource

/-! A joint, late failure on the one-dimensional set of time
queries. The costly prefix circuit is chosen only once per packet. -/
namespace CoastlineQ.Own.Time
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open PNP.ArithmeticTransfer (SourceTransfer)
open PNP.Weaving (Supply)
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) {ι : Type}
def late (x : Qualified A) (t : ℕ) :=
  Bus.horizon (length A x)≤t+1 ∧ t<(packet A x).d

def small (x : Qualified A) (s : Finset ι) (C : ι → RawCircuit) :=
  (∀ i∈s, candidate (packet A x) (C i)) ∧
    32*(∑ i∈s, tally (C i))≤Size.width (length A x)

def together (x : Qualified A) (s : Finset ι) (C : ι → RawCircuit) :=
  ∃ t, late A x t ∧ (¬ActualTraceInv (machine A).toTM (packet A x).cfg t
      (Park.header A) (high (verdictAddr j)) ink) ∧
    ∀ i∈s, Binary.observe (C i) (word A (length A x) t)=true

private theorem bill {n f u : ℕ} (a : 32*f≤Size.width n) (b : 32*u≤Size.width n) :
    128*(f+u)^2≤n^3 := by
  have sum : 16*(f+u)≤Size.width n := by omega
  apply le_trans _ ((Nat.pow_le_pow_left sum 2).trans (Size.square n))
  nlinarith

theorem together_late (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∀ (ι : Type) (s : Finset ι) (C : ι → RawCircuit), small A x s C → together A x s C := by
  obtain ⟨N,h⟩ := common A norm
  refine ⟨max N (Bus.enough j A),fun x l ι s C smalls => ?_⟩
  obtain ⟨u,v⟩ := max_le_iff.mp l
  obtain ⟨E,ok,cost,early⟩ := Bus.protect A x v
  let T : Finset (Option ι) := insert none (s.image some)
  let F : Option ι → RawCircuit := fun z => z.elim E C
  have noneMem : none∉s.image some := by simp
  have one (i : ι) (hi : i∈s) : some i∈T :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi)
  have paid : portfolio A x T F := by
    constructor
    · intro i li
      rcases Finset.mem_insert.mp li with rfl|mem
      · exact ok
      obtain ⟨a,g,rfl⟩ := Finset.mem_image.mp mem
      exact smalls.1 a g
    unfold T
    rw [Finset.sum_insert noneMem,Finset.sum_image (fun _ _ _ _ => Option.some.inj)]
    exact bill cost smalls.2
  obtain ⟨t,d,_,test⟩ := h x u _ T F paid
  have seen : Binary.observe E (word A (length A x) t)=true :=
    test none (Finset.mem_insert_self ..)
  exact ⟨t,⟨le_of_not_gt (fun a => Bool.false_ne_true ((early t a).symm.trans seen)),d⟩,
    Truth.absent A x t,fun i p => test (some i) (one i p)⟩

def after (x : Qualified A) (s : Finset ι) (C : ι → RawCircuit) :=
  ∀ t, late A x t → ∃ i∈s, Binary.observe (C i) (word A (length A x) t)=false

/-- In the remaining sufficient construction the component that
rejects a ticket is permitted to depend on the clock. The common
fee and admissible packet still precede this choice. -/
def build :=
  Nonempty Supply → ∃ (j : ℕ) (A : TM j), fast A ∧ Reset.marked A ∧
    ∀ L, ∃ x : Qualified A, L≤length A x ∧ ∃ (k : ℕ) (C : Fin k → RawCircuit),
      small A x Finset.univ C ∧ after A x Finset.univ C

theorem transfer (h : build) : SourceTransfer := by
  intro z
  obtain ⟨j,M,_,v,q⟩ := h z
  obtain ⟨N,f⟩ := together_late M v
  obtain ⟨x,l,k,C,b,d⟩ := q N
  obtain ⟨t,late,_,hit⟩ := f x l _ _ _ b
  obtain ⟨i,m,v⟩ := d t late
  exact (Bool.false_ne_true (v.symm.trans (hit i m))).elim

theorem strength : build ↔ Complexity.P≠Complexity.NP :=
  ⟨fun h => PNP.ArithmeticTransfer.separation_of_transfer (transfer h),
    fun sep z => (sep (Source.supply z)).elim⟩

end
end CoastlineQ.Own.Time
#print axioms CoastlineQ.Own.Time.together_late
#print axioms CoastlineQ.Own.Time.transfer
#print axioms CoastlineQ.Own.Time.strength

import LapProbe
import LapPrice
import Mathlib.Data.List.OfFn

/-! One genuine positive witness per missed diagonal coordinate.
The same fixed polynomial predicate reads every entry from the raw
binary words. Enumeration and the chosen indexing are mathematical. -/
namespace BarrierRoundTrip.Positive.Lap
open Complexity
open PNP.Replay
open Stars (W)
open Shores (span)
open LapPrice (diagonalOn)
open scoped Classical
noncomputable section

def coords (E : ℕ) : Slot E ≃ (Fin E → Bool) :=
  Fintype.equivOfCardEq (by simp)

def word {E : ℕ} (i : Slot E) : W := List.ofFn (coords E i)

theorem word_inj {E : ℕ} : Function.Injective (word (E:=E)) :=
  fun _ _ h => (coords E).injective (List.ofFn_injective h)

theorem onto {u : W} {E : ℕ} (len : u.length = E) : ∃ i : Slot E, word i = u := by
  subst E
  exact ⟨(coords u.length).symm u.get,by rw [word,Equiv.apply_symm_apply,List.ofFn_get]⟩

/-- The two occurrences of the question address must agree. -/
def ticket (x b : W) := probe x ++ (b ++ probe x)
def mid (x u : W) := (u.drop (span x)).take (span x)

theorem recover {x b : W} (len : b.length = span x) :
    (ticket x b).length = 3*span x ∧ mid x (ticket x b)=b := by
  constructor
  · rw [ticket,List.length_append,List.length_append,width,len];omega
  · unfold mid ticket
    rw [show List.drop (span x) (probe x ++ (b ++ probe x)) = b ++ probe x from
      (by rw [← width x,List.drop_left]),← len,List.take_left]

def chosen (f : W → W) (x u : W) :=
  u=ticket x (mid x u) ∧ miss f x (mid x u)

def mask (f : W → W) (x : W) : Finset (Slot (3*span x)) :=
  Finset.univ.filter fun i => chosen f x (word i)

theorem in_mask (f : W → W) (x : W) (i : Slot (3*span x)) :
    i ∈ mask f x ↔ chosen f x (word i) := by simp [mask]

def losses (f : W → W) (x : W) := keySet (span x) (miss f x)

theorem in_losses (f : W → W) (x b : W) : b ∈ losses f x ↔ miss f x b := by
  rw [losses,mem_keySet]
  exact ⟨And.right,fun h => ⟨h.1.2.1.1.le,h⟩⟩

theorem counts (f : W → W) (x : W) : (mask f x).card = (losses f x).card := by
  apply Finset.card_bij (fun i _ => mid x (word i))
  · intro i hi
    exact (in_losses f x _).mpr ((in_mask f x i).mp hi).2
  · intro i hi j hj eq
    apply word_inj
    exact ((in_mask f x i).mp hi).1.trans
      ((congrArg (ticket x) eq).trans ((in_mask f x j).mp hj).1.symm)
  · intro b hb
    have h := (in_losses f x b).mp hb
    obtain ⟨len,val⟩ := recover h.1.2.1.1
    obtain ⟨i,eq⟩ := onto len
    have e : mid x (word i) = b := by rw [eq,val]
    refine ⟨i,(in_mask f x i).mpr ?_,e⟩
    rw [chosen,e]
    exact ⟨eq,h⟩

theorem has_loss (f : W → W) (x : W) :
    0 < (losses f x).card ↔ x ∈ missed f := by
  rw [Finset.card_pos,Finset.Nonempty]
  exact exists_congr (in_losses f x)

/-- The raw row, column and source are explicit parts of the query. -/
def entry (f : W → W) : Language := {z |
  pairFst (pairSnd z) = pairSnd (pairSnd z) ∧
  chosen f (pairFst z) (pairFst (pairSnd z))}

theorem entry_P {f : W → W} (fp : f ∈ FP) : entry f ∈ P := by
  have fx := pairFst_mem_FP
  have row := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have col := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have addr := mem_FP_comp fx probe_fp
  have len := Shores.span_fp.comp fx
  have b := take_mem_FP (drop_mem_FP row len) len
  have code := Cobham.appendFn_mem_FP addr (Cobham.appendFn_mem_FP b addr)
  have good := valid_fp fx addr (mem_FP_comp (mem_FP_pair fx addr) fp)
  exact FPPred.mem_P ((Board.eq_fp row col).and ((Board.eq_fp row code).and
    ((witness_fp fx addr b).and good.not)))

theorem read_entry (f : W → W) (x : W) (i j : Slot (3*span x)) :
    diagonalOn (mask f x) i j =
      if pair x (pair (word i) (word j)) ∈ entry f then (1 : ℝ) else 0 := by
  simp only [diagonalOn,Matrix.of_apply,entry,Set.mem_ofPred_eq,pairFst_pair,
    pairSnd_pair,in_mask,word_inj.eq_iff,and_comm]

/-- Even the full table from the original certified rows is a single
P test on the raw binary labels. No reader or Supply is required. -/
def equalWords : Language := {z | pairFst z = pairSnd z}
theorem kernel_P : equalWords ∈ P ∧
    ∀ a : Weave.Anchored.Rows, Weave.Anchored.Accepts a →
    ∀ n (i j : Slot (3*n)), PNP.KernelTensor.matrix a n i j =
      if pair (word i) (word j) ∈ equalWords then (1 : ℝ) else 0 := by
  refine ⟨FPPred.mem_P (Board.eq_fp pairFst_mem_FP pairSnd_mem_FP),fun a ha n i j => ?_⟩
  simp only [PNP.KernelTensor.matrix_eq ha,Matrix.one_apply,equalWords,
    Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,word_inj.eq_iff]

end
end BarrierRoundTrip.Positive.Lap
#print axioms BarrierRoundTrip.Positive.Lap.counts
#print axioms BarrierRoundTrip.Positive.Lap.entry_P
#print axioms BarrierRoundTrip.Positive.Lap.read_entry
#print axioms BarrierRoundTrip.Positive.Lap.kernel_P

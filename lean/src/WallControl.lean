import WallFamily
import DPublic

/-!
One uniform polynomial predicate, without side information, agrees
with the closed-ring answer on the entire hard test family. This
establishes a control for the interpretation of the measured cost.
No claim is made on other boards.
-/
namespace Elevator.Wall
open Complexity Complexity.SAT BarrierRoundTrip Finset
open KnotRoundTrip.Next PNP.ClockBridge
open scoped Classical
noncomputable section

def pre := PanelFormula.candidate Pinned.switch ++ [false,false]
def tryWord (k i j l : ℕ) := pre ++ List.ofFn (Inside.profile k i j l)
def succeeds (y : W) (k i j l : ℕ) :=
  ThreeSAT.Witness (pairFst y) (tryWord k i j l)
def detect (y : W) :=
  ∃ k<y.length+1, ∃ i < k, ∃ j < k, ∃ l<2*k, succeeds y k i j l
def control : Language := {y | ¬detect y}

theorem check {y : W → W} {k i j l : W → ℕ} (hy : y∈FP)
    (hk : UnaryFn k) (hi : UnaryFn i) (hj : UnaryFn j) (hl : UnaryFn l) :
    FPPred (fun z => succeeds (y z) (k z) (i z) (j z) (l z)) := by
  have w := Cobham.appendFn_mem_FP (constFn_mem_FP pre) (Inside.f_profile hk hi hj hl)
  have ask : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (ask.comp (mem_FP_pair (mem_FP_comp hy pairFst_mem_FP) w)).of_iff fun _ =>
    mem_pairLang_pair _ _ _

theorem test3 {y : W → W} {k i j : W → ℕ} (hy : y∈FP)
    (hk : UnaryFn k) (hi : UnaryFn i) (hj : UnaryFn j) :
    FPPred (fun z => ∃ l<2*k z, succeeds (y z) (k z) (i z) (j z) l) := by
  apply Inside.limited ((UnaryFn.const 2).mul hk)
  exact check (mem_FP_comp pairFst_mem_FP hy) hk.lift hi.lift hj.lift UnaryFn.index

theorem test2 {y : W → W} {k i : W → ℕ} (hy : y∈FP) (hk : UnaryFn k) (hi : UnaryFn i) :
    FPPred (fun z => ∃ j < k z, ∃ l<2*k z, succeeds (y z) (k z) (i z) j l) := by
  apply Inside.limited hk
  exact test3 (mem_FP_comp pairFst_mem_FP hy) hk.lift hi.lift UnaryFn.index

theorem test1 {y : W → W} {k : W → ℕ} (hy : y∈FP) (hk : UnaryFn k) :
    FPPred (fun z => ∃ i < k z, ∃ j < k z, ∃ l<2*k z, succeeds (y z) (k z) i j l) := by
  apply Inside.limited hk
  exact test2 (mem_FP_comp pairFst_mem_FP hy) hk.lift UnaryFn.index

theorem fast : control∈P := by
  have t : FPPred detect := by
    unfold detect
    apply Inside.limited ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))
    exact test1 pairFst_mem_FP UnaryFn.index
  exact FPPred.mem_P t.not

variable {k : ℕ} {u v : Inside.Data k}
theorem candidate {i j r : Fin k} (neq : u (i,j,r)≠v (i,j,r)) :
    let t := Inside.bit r (u (i,j,r))
    succeeds (input u v) k i.val j.val t.val := by
  intro t
  let w := List.ofFn (Inside.profile k i.val j.val t.val)
  have good := Inside.chart i j t
  have ok : CNF.evalTotal (Inside.plan k i.val j.val t.val) (Inside.formula u v)=true :=
    Inside.obey (u:=u) (v:=v) good neq
  have read (a : ℕ) (bound : a≤Inside.last k) :
      Assignment.get w a = Inside.plan k i.val j.val t.val a := by
    rw [Assignment.get,List.getElem?_eq_getElem (by unfold w;rw [List.length_ofFn];omega)]
    simp only [w,List.getElem_ofFn];rfl
  have f : ThreeSAT.Witness (src u v).encode w := by
    refine ⟨⟨_,rfl,?_,?_⟩,(Inside.blank u v).2⟩
    · have cap : Inside.last k≤(src u v).encode.length := Inside.fits _ _
      unfold w;rw [List.length_ofFn];omega
    · rw [←CNF.evalTotal_get_internal]
      apply Eq.trans _ ok
      apply CNF.evalTotal_eq_of_agree_internal
      exact fun c hc a ha => read _ (Inside.all_small u v c hc a ha)
  rw [succeeds,input,board,pairFst_pair]
  exact give (a:=[false,false]) (r:=Pinned.switch) rfl f
    ⟨rfl,rfl,(read _ (Nat.zero_le _)).trans good.start⟩

theorem reads (u v : Inside.Data k) :
    input u v∈control ↔ input u v∈Circuit.closed := by
  rw [language]
  constructor
  · intro h
    by_contra diff
    obtain ⟨⟨i,j,r⟩,ne⟩ := Function.ne_iff.mp diff
    have pos : 0<k := Nat.zero_lt_of_lt i.isLt
    have p := (bounds k pos).1
    have z : k≤k^4 := Nat.le_self_pow (by decide) _
    exact h ⟨k,by rw [dimension];omega,i.val,i.isLt,j.val,j.isLt,_,(Inside.bit r (u (i,j,r))).isLt,
      candidate ne⟩
  · rintro rfl
    rintro ⟨m,_,i,_,j,_,l,_,hit⟩
    rw [succeeds,input,board,pairFst_pair] at hit
    have live : PNP.PrefixLanguage.Live (complete (src u u)).encode pre :=
      ⟨_,hit,List.prefix_append _ _⟩
    have bad := (address_truth u u [false,false] rfl Pinned.switch).mp live
    exact bad.elim (by decide : Pinned.switch≠Weave.OddCube.origin) (fun e => e.2 rfl)

theorem one_message (k b : ℕ) :
    (∃ (encode : Inside.Data k → Fin b → Bool) (read : (Fin b → Bool) → Inside.Data k → Prop),
       ∀ u v, read (encode u) v ↔ input u v∈Circuit.closed) ↔ k^3≤b := by
  constructor
  · rintro ⟨code,d,h⟩
    have inj : Function.Injective code := by
      intro u v e
      apply (language u v).mp
      apply (h u v).mp
      rw [e]
      exact (h v v).mpr ((language _ _).mpr rfl)
    have bound := Fintype.card_le_of_injective _ inj
    rw [Inside.population,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  · intro le
    have h : Fintype.card (Inside.Data k) ≤ Fintype.card (Fin b → Bool) := by
      rw [Inside.population,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) le
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨g,fun w v => w=g v,fun u v => g.injective.eq_iff.trans (language u v).symm⟩

end
end Elevator.Wall
#print axioms Elevator.Wall.fast
#print axioms Elevator.Wall.reads
#print axioms Elevator.Wall.one_message

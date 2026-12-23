import VLOriginalRead
import FixedTests
import BoardMatrix

/-!
Two monotonically ordered parameters: the genuine fixed table
inventory and a finite query box. Count negative queries whose report
has a positive witness inside the same box. No guessed decoder, agreed
endpoint, or externally supplied positive bit is used by an entry test.
-/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open Complexity PNP BarrierRoundTrip
open Source (Word)
open LivePairs (Query yes view)
variable {h k L M : ℕ} {u v : Query}

def words (L : ℕ) := keySet L (fun _ => True)
def domain (L : ℕ) := (words L) ×ˢ (words L)
def positive (L : ℕ) := (domain L).filter yes
def related (k L : ℕ) (u : Query) := ∃ v ∈ positive L, view k u=view k v
def enlarged (k L : ℕ) := (domain L).filter (related k L)
def missed (k L : ℕ) := enlarged k L \ positive L
def defect (k L : ℕ) := (missed k L).card

theorem letters {x : Word} : x∈words L ↔ x.length≤L := by simp [words,mem_keySet]
theorem member : u∈domain L ↔ u.1.length≤L ∧ u.2.length≤L := by
  rw [domain,Finset.mem_product,letters,letters]
theorem on : u∈positive L ↔ u∈domain L ∧ yes u := Finset.mem_filter
theorem enlarged_iff : u∈enlarged k L ↔ u∈domain L ∧ related k L u := Finset.mem_filter

theorem contains (k L : ℕ) : positive L ⊆ enlarged k L := by
  intro u a
  exact enlarged_iff.mpr ⟨(on.mp a).1,u,a,rfl⟩

theorem wrong : u∈missed k L ↔ u∈domain L ∧ ¬yes u ∧ related k L u := by
  rw [missed,Finset.mem_sdiff,enlarged_iff,on]
  tauto

theorem size (k L : ℕ) :
    (enlarged k L).card=(positive L).card+defect k L := by
  have e := Finset.card_sdiff_add_card_eq_card (contains k L)
  rw [add_comm] at e
  exact e.symm

theorem step (le : L≤M) : domain L ⊆ domain M :=
  fun _ h => member.mpr ⟨(member.mp h).1.trans le,(member.mp h).2.trans le⟩

theorem expand (k : ℕ) (le : L≤M) : missed k L ⊆ missed k M := by
  intro u a
  obtain ⟨first,no,v,b,e⟩ := wrong.mp a
  exact wrong.mpr ⟨step le first,no,v,on.mpr ⟨step le (on.mp b).1,(on.mp b).2⟩,e⟩

theorem finer (le : h≤k) (L : ℕ) : missed k L ⊆ missed h L := by
  intro u a
  obtain ⟨first,no,v,b,e⟩ := wrong.mp a
  exact wrong.mpr ⟨first,no,v,b,LivePairs.lower le e⟩

theorem monotone (k L : ℕ) :
    Monotone (defect k) ∧ Antitone (fun h => defect h L) :=
  ⟨fun _ _ le => Finset.card_le_card (expand _ le),
   fun _ _ le => Finset.card_le_card (finer le _)⟩

theorem collide (k : ℕ) : (∃ L, 0<defect k L) ↔
    ∃ p : LivePairs.Pair, LivePairs.opp p ∧ LivePairs.same k p := by
  constructor
  · rintro ⟨L,big⟩
    obtain ⟨u,s⟩ := Finset.card_pos.mp big
    obtain ⟨_,n,v,m,e⟩ := wrong.mp s
    exact ⟨(v,u),⟨(on.mp m).2,n⟩,e.symm⟩
  · rintro ⟨⟨u,v⟩,⟨a,b⟩,e⟩
    let N := u.1.length+u.2.length+v.1.length+v.2.length
    have s : u∈domain N := member.mpr (by unfold N;omega)
    have t : v∈domain N := member.mpr (by unfold N;omega)
    have eq : view k u=view k v := e
    exact ⟨N,Finset.card_pos.mpr ⟨v,wrong.mpr ⟨t,b,u,on.mpr ⟨s,a⟩,eq.symm⟩⟩⟩

theorem criterion :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ L, 0<defect k L) ∧
    (P=NP ↔ ∃ k, ∀ L, defect k L=0) := by
  have h : ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ L, 0<defect k L :=
    LivePairs.levels.trans (forall_congr' fun k => (collide k).symm)
  refine ⟨h,?_⟩
  have e := (not_congr (Positive.Lap.r1_strength.symm.trans h))
  simpa only [ne_eq,not_not,not_forall,not_exists,Nat.not_lt,Nat.le_zero] using e

/-- Every finite box eventually has zero defect, with a level that
may depend on the box. -/
theorem finite_column (L : ℕ) : ∃ k, ∀ h≥k, defect h L=0 := by
  let n := 3*L+2
  let T : Language := {z | z.take n ∈ PrefixLanguage.language}
  have fp : T ∈ P :=
    FPPred.mem_P (FPPred.of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const n))
      (L:=n) (fun _ => List.length_take_le _ _) (fun v => v∈PrefixLanguage.language))
  have actual (u : Query) (d : u∈domain L) : FixedTests.packed u ∈ T ↔ yes u := by
    have size : (FixedTests.packed u).length≤n := by
      rw [FixedTests.packed,pair_length]
      have := member.mp d
      unfold n;omega
    change (FixedTests.packed u).take n ∈ PrefixLanguage.language ↔ _
    rw [List.take_of_length_le size]
    exact mem_pairLang_pair _ _ _
  obtain ⟨k,c⟩ := (FixedTests.test_iff T).mp fp
  refine ⟨k,fun h le => Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)⟩
  intro u bad
  obtain ⟨ud,no,v,d,same⟩ := wrong.mp bad
  have dt := on.mp d
  have flags : decide (FixedTests.packed u ∈ T)=decide (FixedTests.packed v ∈ T) :=
    (c.mono le).constant_on_types same
  exact no ((actual _ ud).mp ((decide_eq_decide.mp flags).mpr ((actual _ dt.1).mpr dt.2)))

def label (k : ℕ) (s : List ℕ) := ∃ u : Query, yes u ∧ view k u=s
def accept (k : ℕ) (u : Query) := label k (view k u)

theorem accept_fp (k : ℕ) {a b : Word → Word} (ha : a∈FP) (hb : b∈FP) :
    FPPred fun z => accept k (a z,b z) :=
  (FixedTests.read k (label k)).comp (mem_FP_pair ha hb)

theorem emulates (h : yes u) (k : ℕ) : accept k u := ⟨u,h,rfl⟩

/-- A finite, generally unknown cutoff covers all globally reachable
positive signatures. There is no request for a uniform algorithm in k. -/
theorem stabilizes (k : ℕ) :
    ∃ B, ∀ L≥B, ∀ u : Query, accept k u ↔ related k L u := by
  let A := (LivePairs.small k).toFinset.filter (label k)
  have rep (s : ↥A) : ∃ u, yes u ∧ view k u=s.val := (Finset.mem_filter.mp s.property).2
  choose p hp using rep
  let size (s : ↥A) := (p s).1.length+(p s).2.length
  refine ⟨Finset.univ.sup size,fun L le u => ?_⟩
  constructor
  · intro ok
    let s : ↥A := ⟨view k u,Finset.mem_filter.mpr ⟨(LivePairs.small k).mem_toFinset.mpr
      ⟨u,rfl⟩,ok⟩⟩
    have lim : size s≤L := le_trans (Finset.le_sup (f:=size) (Finset.mem_univ s)) le
    unfold size at lim
    exact ⟨p s,on.mpr ⟨member.mpr (by omega),(hp s).1⟩,(hp s).2.symm⟩
  · rintro ⟨v,m,e⟩
    exact ⟨v,(on.mp m).2,e.symm⟩

end
end VerifierLift.Inventory

import FWEndgame
import LapClosure

/-! The remaining problem can require a single positive ticket to defeat
    the whole prescribed finite menu, outside all pinned equality panels
    and an arbitrary finite exceptional set. Neither direction supplies
    the unproved existence of this ticket. -/
namespace FinalWeave.Endgame
open Complexity BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {g : W → W}

def conjunction : List Gate → Gate
  | [] => fun _ _ => true
  | d::ds => fun x a => d x a && conjunction ds x a

theorem all_decline (ds : List Gate) (x a : W) :
    conjunction ds x a=true ↔ ∀ d ∈ ds, d x a=true := by
  induction ds with
  | nil => simp [conjunction]
  | cons d ds ih => simp [conjunction,ih]

theorem ready_all (ds : List Gate) (ok : ∀ d∈ds, Ready g d) :
    Ready g (conjunction ds) := by
  induction ds with
  | nil =>
    refine ⟨(FPPred.const True).of_iff (fun _ => by simp [conjunction]),?_⟩
    exact fun _ _ _ v => (Bool.false_ne_true v.symm).elim
  | cons d ds ih =>
    have first := ok _ (List.mem_cons_self ..)
    have rest := ih (fun r h => ok _ (List.mem_cons_of_mem _ h))
    refine ⟨(first.1.and rest.1).of_iff (fun _ => by simp [conjunction]),?_⟩
    intro x a legal passes
    by_cases h : d x a=false
    · exact first.2 x a legal h
    apply rest.2 x a legal
    simpa [conjunction,Bool.eq_true_of_not_eq_false h] using passes

abbrev root (x : W) := Shores.repeated x false

theorem root_valid (x : W) : root x ∈ Thread.ports x :=
  Thread.allowed.mpr List.length_replicate

theorem actual_price {x : W} (built : Thread.Built x (g x))
    (on : Stars.live (g x) (root x)) {d : Gate} (reject : d x (root x)=true) :
    3≤Plain.price x (g x) (d x) := by
  have v : (Plain.discarded x (g x) (d x)).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨root_valid x,reject,on⟩⟩
  have count := Finset.card_pos.mpr v
  rw [Plain.amount built]
  omega

theorem hits_all (built : ∀ x, Thread.Built x (g x)) (d : Gate) (ok : Ready g d)
    (wins : ∀ x ∈ Shores.SAT3, d x (root x)=false) : P=NP := by
  apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply (ok.1.comp (mem_FP_pair id_mem_FP (Shores.repeated_fp false))).not.of_iff
  intro x
  rw [pairFst_pair,pairSnd_pair,id_eq]
  constructor
  · intro h
    exact (Plain.zero_live (built x)).mp (ok.2 x _ (root_valid x) (Bool.eq_false_iff.mpr h))
  · intro sat claim
    exact Bool.false_ne_true ((wins x sat).symm.trans claim)

def OutsideMenu (g : W → W) :=
  ∀ (ds : List Gate), (∀ d∈ds, Ready g d) → ∀ S : Finset W,
    ∃ x w, ¬Tested x ∧ x∉S ∧ SAT.ThreeSAT.Witness x w ∧ Stars.live (g x) (root x) ∧
      ∀ d∈ds, d x (root x)=true ∧ 3≤Plain.price x (g x) (d x)

theorem outside_menu (fp : g∈FP) (built : ∀ x, Thread.Built x (g x)) :
    OutsideMenu g ↔ P ≠ NP := by
  constructor
  · intro win eq
    obtain ⟨d,fast,cost⟩ := (Plain.precise_iff fp built).mpr eq
    have ready : Ready g d := ⟨fast,fun x => (cost x).1⟩
    obtain ⟨x,_,_,_,_,_,hit⟩ := win [d] (by simpa) ∅
    exact (cost x).2.not_ge (hit _ (List.mem_singleton.mpr rfl)).2
  intro sep ds pub S
  obtain ⟨r,safe,cheap⟩ := with_extra built S
  have law : Ready g (conjunction (r::ds)) :=
    ready_all _ (by simpa only [List.forall_mem_cons] using And.intro safe pub)
  have missing : ¬∀ x ∈ Shores.SAT3, conjunction (r::ds) x (root x)=false :=
    fun all => sep (hits_all built _ law all)
  push Not at missing
  obtain ⟨x,good,omitted⟩ := missing
  have refusal := (all_decline _ _ _).mp (Bool.eq_true_of_not_eq_false omitted)
  have active := (Plain.zero_live (built x)).mpr good
  have avoid : ¬(Tested x ∨ x∈S) := by
    intro bad
    have fee := actual_price (built x) active (refusal r (List.mem_cons_self ..))
    rw [cheap x bad] at fee
    omega
  obtain ⟨w,checks⟩ := (SAT.ThreeSAT.mem_language_iff_witness x).mp good
  refine ⟨x,w,fun h => avoid (.inl h),fun h => avoid (.inr h),checks,active,fun d mem => ?_⟩
  have no := refusal d (List.mem_cons_of_mem _ mem)
  exact ⟨no,actual_price (built x) active no⟩

theorem transfer (fp : g∈FP) (built : ∀ x, Thread.Built x (g x)) :
    OutsideMenu g ↔ PNP.ArithmeticTransfer.SourceTransfer :=
  (outside_menu fp built).trans Positive.Lap.r1_strength.symm

end
end FinalWeave.Endgame
#print axioms FinalWeave.Endgame.ready_all
#print axioms FinalWeave.Endgame.hits_all
#print axioms FinalWeave.Endgame.outside_menu
#print axioms FinalWeave.Endgame.transfer

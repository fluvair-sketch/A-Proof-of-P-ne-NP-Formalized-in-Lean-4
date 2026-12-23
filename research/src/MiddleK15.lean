import ReturnInstances
import MiddleGap

/-!
Feed only the new, fully readable P board to both arms. Rebuild a
K15 plate from its admissible directions, never from the source
assignment or formula. Count separately the independent right
witnesses and the ones that also pass the left/right K15 cut.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT LivePairs LiveFork FixedTests BarrierRoundTrip
open Weave.OddCube (Corner)
open TwistSeal (Rail charge)
open scoped Classical
noncomputable section

variable {G : W → W} (g : Reverse.Compiler G)
def fresh (G : W → W) (m : State) (a : Slot) := Reverse.first G (seed m) a
def rebuild (G : W → W) (a : Slot) (z : W) := fresh G (state z) a
def activePorts (G : W → W) (m : State) (i : Corner) := Reverse.sectionAt G (seed m) i true
def matched (G : W → W) (m : State) (l : W) (i : Corner) :=
  activePorts G m i ∩ compatible m l
def signal (G : W → W) (m : State) (l : W) (i : Corner) (j : ℤ) : Rail :=
  fun s => decide (j=0) && decide ((if s then (matched G m l i).card
    else (Reverse.sectionAt G (seed m) i false).card)%2=1)

theorem available (m : State) (a : Slot) :
    pair (seed m).1 (Reverse.port (seed m) a)∈Reverse.family ↔ accepts m a := by
  let val := fun i : Fin 2 => if i=0 then a.1 else a.2
  have e (i : Fin 2) : (Reverse.port (seed m) a)[i.val]?.getD false=val i := by
    rcases ((by decide : ∀ i : Fin 2, i=0 ∨ i=1) i) with rfl|rfl <;> rfl
  have live (i : Fin 2) : PNP.PrefixLanguage.Live (seed m).1 ((seed m).2++[val i]) ↔
      allow m (val i)=true := left_bit _ _
  simp only [Reverse.family,Set.mem_ofPred_eq,Reverse.next,pairFst_pair,pairSnd_pair,Reverse.owner,e,live]
  have finite : ∀ M : State, ∀ t : Slot,
      (∃ i : Fin 2, allow M (if i=0 then t.1 else t.2)=true) ↔ accepts M t := by
    unfold accepts
    simp only [Bool.exists_bool]
    decide
  exact finite m a

include g

theorem rebuild_fp (a : Slot) : rebuild G a∈FP := by
  have t := mem_FP_pair left_fast (constFn_mem_FP [])
  have f := mem_FP_comp t (Reverse.quick_first g a)
  apply mem_FP_of_eq f
  intro z
  exact Reverse.transfer_at G a (seed (state z))

theorem vertex (m : State) (a : Slot) : Stars.vertex (G (seed m).1) (Reverse.port (seed m) a) := by
  apply (g.width _ _).mpr
  simp only [Reverse.port,seed,Reverse.seats,List.length_append,pair_length,List.length_replicate,
    List.length_cons,List.length_nil,Shores.span]
  omega

theorem raw (m : State) (i : Corner) :
    Reverse.sectionAt G (seed m) i false=Finset.univ ∧ activePorts G m i = opened m := by
  constructor
  · ext a
    rw [Reverse.sectionAt,Finset.mem_filter]
    exact ⟨And.left,fun p => ⟨p,show ∃ w, Plain.firstRoute _ _ i w from
      ⟨_,Plain.present (g.link _) (vertex g m a) i⟩⟩⟩
  · ext a
    have e : Plain.occupied (G (seed m).1) (Reverse.port (seed m) a) i true ↔ accepts m a :=
      (Return.second_iff (g.link _) _ i).trans
        ((g.rule _ _ (vertex g m a)).trans (available m a))
    simp only [activePorts,Reverse.sectionAt,opened,Finset.mem_filter,e]

theorem joined {m : State} {l : W} (p : acceptsLeft m l) (i : Corner) :
    matched G m l i = Finset.univ.erase (lost (phase l)) := by
  rw [matched,(raw g _ _).2,align p,Finset.inter_eq_right]
  intro a t
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,phase l,lread p,(Finset.mem_erase.mp t).1⟩

theorem charges {l : W} (p : acceptsLeft both l) (i : Corner) :
    Reverse.current G (seed both) i=(fun _ _ => false) ∧ signal G both l i=charge := by
  have s : (Reverse.sectionAt G (seed both) i false).card=4 := by
    rw [(raw g _ _).1];simp [Reverse.Slot]
  have u : (Reverse.sectionAt G (seed both) i true).card=4 :=
    (congrArg Finset.card (raw g both i).2).trans erased.1
  have t : (matched G both l i).card=3 := by
    rw [joined g p,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Reverse.Slot]
  constructor
  · funext j a
    cases a <;> simp [Reverse.current,s,u]
  · funext j a
    cases a <;> simp [signal,charge,t,s]

theorem second_only {l : W} (p : acceptsLeft both l) (i : Corner)
    (n : ℕ) (v : FiberBalance.Rails) (r : ℤ → Bool)
    (closed : PlainSeal.closed n v) (clean : Return.cleanToMiddle (signal G both l i) n v r) :
    FiberBalance.bulk n (Return.rightErrors v r)=true ∧
    ∃ j : ℤ, 0<j ∧ j≤n ∧ ∃ s, Return.defect (signal G both l i) v r j s :=
  Return.compulsory (charges g p i).2 n v r closed clean

/-- A positive witness is present on the native right arm even at
the unique port unable to agree with the selected left word. -/
theorem genuine {l : W} (p : acceptsLeft both l) (i : Corner) :
    let a := lost (phase l)
    (∃ v, Reverse.useSecond (fresh G both a) i v) ∧
    (right both a).encode∈ThreeSAT.language ∧
    (∀ r, acceptsRight both a r → ¬∃ x, matchPlate l r x) ∧
    a∉matched G both l i := by
  intro a
  have v := vertex g both a
  have e := Return.handoff (g.link _) v
  have t := independent_vs_joined p
  refine ⟨?_,t.2.2.2.1,fun r h => (t.2.2.2.2 r h).2,?_⟩
  · unfold Reverse.useSecond Reverse.origin Reverse.address fresh Reverse.first
    rw [e.2.1,pairFst_pair,pairSnd_pair]
    exact (Return.second_iff (g.link _) _ _).mpr
      ((g.rule _ _ v).mpr ((available both a).mpr (free a)))
  · rw [joined g p]
    exact Finset.notMem_erase _ _

omit g in
theorem old_ticket {q : Query} {b : Bool} (f : Forced q b) :
    possibilities (packed q) = one b ∧
    ∀ l r, asks (question (possibilities (packed q)) false l r) ↔
      asks (question (possibilities (packed q)) true l r) := by
  have e : possibilities (packed q) = one b := by
    apply forced
    intro t
    rw [branch,packed,pairFst_pair,pairSnd_pair]
    exact f.2 t
  exact ⟨e,fun l r => by rw [e];exact rigid _ _ _⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.rebuild_fp
#print axioms Elevator.Middle.raw
#print axioms Elevator.Middle.charges
#print axioms Elevator.Middle.second_only
#print axioms Elevator.Middle.genuine
#print axioms Elevator.Middle.old_ticket

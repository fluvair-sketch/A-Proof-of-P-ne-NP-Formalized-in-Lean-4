import OwnCubeBundleEnd

/-! The ordinary globally mandatory rows occur first. Each has
its literal on-line code as a global single-fault witness. This
continues to use the original list program, including ties. -/
namespace CoastlineQ.Own.Cube.Bundle.Trail
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p r : W} {D F H : W → W} {n t u : ℕ} {T : Finset W}

namespace Final

theorem mem (a : Final F H p n T) (h : t≤n) :
    r∈(log F H p t).tests ↔ ∃ u<t, failure F H p u=r := by
  induction t with
  | zero => simp [log,start]
  | succ t ih =>
    rw [(a.rows t h).2.2.2.1]
    change r ∈ (failure F H p t :: (log F H p t).tests) ↔ _
    rw [List.mem_cons,ih (Nat.le_of_lt h)]
    constructor
    · rintro (x|⟨u,lt,eq⟩)
      · exact ⟨_,Nat.lt_succ_self t,x.symm⟩
      exact ⟨u,lt.trans (Nat.lt_succ_self _),eq⟩
    rintro ⟨u,lt,eq⟩
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|less
    · exact .inl eq.symm
    exact .inr ⟨u,less,eq⟩

theorem appears (a : Final F H p n T) : r∈T ↔ ∃ t<n, failure F H p t=r := by
  rw [←a.stop,List.mem_toFinset]
  exact a.mem le_rfl

theorem earlier (a : Final F H p n T) (lt : u<t) (time : t<n) :
    failure F H p u≠failure F H p t :=
  fun e => (a.rows t time).2.2.1 ((a.mem time.le).mpr ⟨u,lt,e⟩)

theorem different (a : Final F H p n T) : Function.Injective (fun i : Fin n => failure F H p i) := by
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (a.earlier h j.isLt e).elim
  · exact Fin.ext h
  exact (a.earlier h i.isLt e.symm).elim

set_option maxHeartbeats 830000 in
theorem diagonal (a : Final F H p n T) (ht : t<n) (hu : u<n) :
    ¬demand p (answer F H p t) (failure F H p u) ↔ u=t := by
  rw [(a.rows t ht).2.1.2.2 _ (a.rows u hu).2.1.1]
  constructor
  · intro h
    rcases lt_trichotomy u t with e|e|e
    · exact (a.earlier e ht h).elim
    · exact e
    exact (a.earlier e hu h.symm).elim
  intro e
  rw [e]

theorem no_reuse (a : Final F H p n T) : Function.Injective (fun i : Fin n => answer F H p i) := by
  intro i j e
  have bad := (a.diagonal i.isLt i.isLt).mpr rfl
  change answer F H p i=answer F H p j at e
  rw [e] at bad
  exact Fin.ext ((a.diagonal j.isLt i.isLt).mp bad)

variable (a : Final F H p n T) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (fav : Prefers D) (tryD : Tries D H F) (keeps : Keeps H)
include a valid no fav tryD keeps

theorem preferred (ht : t<n) (room : ¬forcedSet p⊆(log F H p t).tests.toFinset) :
    answer F H p t=Feedback.Native.print D p (log F H p t).tests ∧
    Fault p (answer F H p t) (failure F H p t) ∧ failure F H p t∈forcedSet p := by
  let v := log F H p t
  have ready := (a.prefixAt t ht.le).1
  obtain ⟨ok,one⟩ := fav p v.tests ready.typed (some_fault valid no ready.typed room)
  have eq : answer F H p t=Feedback.Native.print D p v.tests :=
    tryD p v.tests v.archive ready.typed (solo_first ready.typed ready.cert keeps ok one)
  have listed := (a.rows t ht).2.1
  have miss := (listed.2.2 _ listed.1).mpr rfl
  obtain ⟨z,l,only⟩ := one
  rw [eq] at miss
  have unique := (only _ (a.core.typed _ listed.1)).mp miss
  subst z
  have f : Fault p (answer F H p t) (failure F H p t) := by rw [eq];exact ⟨ok.1,l,only⟩
  exact ⟨eq,f,member.mpr (compulsory f)⟩

theorem phase (ht : t<n) :
    (failure F H p t∈forcedSet p ↔ t<(forcedSet p).card) ∧
    (t<(forcedSet p).card → Fault p (answer F H p t) (failure F H p t)) := by
  have size (i) (l : i≤n) : (log F H p i).tests.toFinset.card=i := by
    obtain ⟨v,m,_⟩ := a.prefixAt i l
    rw [List.toFinset_card_of_nodup v.distinct,m]
  have promote (early : t<(forcedSet p).card) :=
    preferred a valid no fav tryD keeps ht (fun cover =>
      early.not_ge ((Finset.card_le_card cover).trans_eq (size t ht.le)))
  refine ⟨⟨fun req => ?_,fun h => (promote h).2.2⟩,fun h => (promote h).2.1⟩
  have absent := (a.rows t ht).2.2.1
  have subset : (log F H p t).tests.toFinset⊂forcedSet p := by
    refine ⟨fun z m => ?_,fun all => absent (List.mem_toFinset.mp (all req))⟩
    obtain ⟨u,l,rfl⟩ := (a.mem ht.le).mp (List.mem_toFinset.mp m)
    have time := l.trans ht
    have room : ¬forcedSet p⊆(log F H p u).tests.toFinset := by
      intro cover
      obtain ⟨k,g,eq⟩ := (a.mem time.le).mp (List.mem_toFinset.mp (cover req))
      exact a.earlier (g.trans l) ht eq
    exact (preferred a valid no fav tryD keeps time room).2.2
  exact (size t ht.le).symm.trans_lt (Finset.card_lt_card subset)

end Final
end
end CoastlineQ.Own.Cube.Bundle.Trail
#print axioms CoastlineQ.Own.Cube.Bundle.Trail.Final.diagonal
#print axioms CoastlineQ.Own.Cube.Bundle.Trail.Final.phase

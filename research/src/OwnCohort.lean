import OwnDonorTriple
import OwnOutTruth
import OwnContextCount

/-! Keep the actual output-read context along one backwards route.
Every additional constraint is one original OUT position. With these
positions fixed, a minimal boundary conflict uses exactly three WORK
positions, never a fourth unverified output. -/
namespace CoastlineQ.Own.Witnesses
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Lineage AllBack Backward
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A)
    (U : Qualified A → Prop) (S : Set Bits)

def restrict (D : Finset ℕ) (y : Qualified A) :=
  U y ∧ ∀ i∈D, (packet A y).cfg.output.cells i=(packet A x).cfg.output.cells i

structure Missing (t h : ℕ) (a : Addr) (n : Node (packet A x)) : Prop where
  fit : NativeFits (packet A x).w t n.ctrl a
  work : WorkPair a
  support : n.key t a∈layer (packet A x) S h
  inside : n.key t a∈S
  missing : ¬havePair A U t n.ctrl a n.values

def uniformRead (_t : ℕ) (r : Row (packet A x)) :=
  ∀ y, U y → (packet A y).cfg.output.cells r.ctrl.outHead=r.old (.inr true)

/-- Each edge points to an actual ordered premise of this very
KEEP. A route ends either at its declared depth or at an identified
three-way obstruction with three real, distinct donors. -/
inductive Route : ℕ → ℕ → Addr → Node (packet A x) → Prop
  | last {t a n} (absent : Missing A x U S t 0 a n) : Route t 0 a n
  | split {t h a n} (r : Row (packet A x))
      (absent : Missing A x U S (t+1) (h+1) a n)
      (kept : Kept (packet A x) S t h a r) (post : r.post a=n)
      (same : uniformRead A x U t r) (star : Triple A x U t a r) :
      Route (t+1) (h+1) a n
  | step {t h a n} (r : Row (packet A x))
      (absent : Missing A x U S (t+1) (h+1) a n)
      (kept : Kept (packet A x) S t h a r) (post : r.post a=n)
      (same : uniformRead A x U t r)
      (f : Fin 2 → Donors.Slot) (ord : StrictMono (fun i => rowIndex (f i)))
      (distinct : Function.Injective (fun i => extendAddr r.ctrl a (f i)))
      (next : Route t h (fun i => extendAddr r.ctrl a (f i)) ⟨r.ctrl,fun i => r.old (f i)⟩) :
      Route (t+1) (h+1) a n

variable {A x U S} {D : Finset ℕ} {h b t : ℕ} {a : Addr} {n : Node (packet A x)}

theorem Family.restrict (fam : Family A x U) (D : Finset ℕ) :
    Family A x (Witnesses.restrict A x U D) :=
  ⟨⟨fam.here,fun _ _ => rfl⟩,fun y h => fam.same y h.1,fun y h => fam.positive y h.1⟩

theorem restriction {i : ℕ} :
    restrict A x (restrict A x U {i}) D=restrict A x U (insert i D) := by
  funext y
  exact propext (by simp [restrict,and_assoc])

theorem Missing.narrow (a0 : Missing A x U S t h a n) (D : Finset ℕ) :
    Missing A x (restrict A x U D) S t h a n := by
  refine ⟨a0.fit,a0.work,a0.support,a0.inside,?_⟩
  rintro ⟨y,⟨u,k,v⟩,f⟩
  exact a0.missing ⟨y,⟨u.1,k,v⟩,f⟩

theorem develop (norm : Reset.marked A) (fam : Family A x U)
    (pin : Output.anchored (packet A x) b) (time : h≤t)
    (absent : Missing A x U (jointly (packet A x) b) t h a n) :
    ∃ D : Finset ℕ, D.card≤h ∧
      Route A x (restrict A x U D) (jointly (packet A x) b) t h a n := by
  induction h generalizing U t a n with
  | zero => exact ⟨∅,by simp,.last (absent.narrow ∅)⟩
  | succ h ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    obtain ⟨r,k,e⟩ := peel (Own.legal A x).1.fit absent.fit absent.support
    let I := r.ctrl.outHead
    let Y := restrict A x U {I}
    have uniform (D : Finset ℕ) : uniformRead A x (restrict A x U (insert I D)) t r := by
      intro y hit
      exact (hit.2 I (Finset.mem_insert_self ..)).trans (Output.old_out pin k).symm
    have fixed : ∀ y, present A Y t r.ctrl y →
        cells A t y (.out r.ctrl.outHead)=r.old (.inr true) := by
      intro y occ
      exact Output.stable_read (fam.restrict {I}) k pin y occ (occ.1.2 I (Finset.mem_singleton_self _))
    have miss : ¬havePair A Y (t+1) (r.post a).ctrl a (r.post a).values := by
      rw [e];exact (absent.narrow {I}).missing
    rcases branch norm (fam.restrict {I}) absent.work k fixed miss with child|star
    · obtain ⟨f,ord,dist,work,s,bad⟩ := child
      let addr := fun i => extendAddr r.ctrl a (f i)
      let m : Node (packet A x) := ⟨r.ctrl,fun i => r.old (f i)⟩
      have fit := (Early.oldFits k.dec).1
      have next : Missing A x Y (jointly (packet A x) b) t h addr m :=
        ⟨⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,fun i => k.addresses (f i)⟩,
          work,s,AllBack.descend (joint_closed _ _) h s,bad⟩
      obtain ⟨D,low,route⟩ := ih (fam.restrict {I}) (by omega) next
      rw [restriction] at route
      exact ⟨insert I D,(Finset.card_insert_le ..).trans (Nat.succ_le_succ low),
        .step r (absent.narrow _) k e (uniform D) f ord dist route⟩
    · exact ⟨{I},by simp,.split r (absent.narrow _) k e (uniform ∅) star⟩

theorem shrink {P : Packet} {S : Set Bits} {k : ℕ} (base : closed P (view P S)) (small : k≤h) :
    layer P S h⊆layer P S k := by
  induction k generalizing h with
  | zero => exact AllBack.descend base _
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h => exact fun _ u => AllBack.increase (ih (by omega : k≤h)) u

end
end CoastlineQ.Own.Witnesses
#print axioms CoastlineQ.Own.Witnesses.develop
#print axioms CoastlineQ.Own.Witnesses.shrink

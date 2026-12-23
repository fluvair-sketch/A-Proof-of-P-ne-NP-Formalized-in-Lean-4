import FWSource

/-! A counterexample row at the actual clock of one packet.
No global realization of a family of local records is postulated. -/
namespace CoastlineQ.Own.WeaveCut
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced allowed view)
open _root_.CoastlineQ.Own.Origin (stable H back out oldAddr Port remove)
open scoped Classical
noncomputable section
variable {P : Packet} {S : Set Bits} {t : ℕ} {m : Meta P.D.toTM.Q}
  {a : Addr} {v : Old} {Y : Set Old}

def hole (P : Packet) (S : Set Bits) (t : ℕ) (m : Meta P.D.toTM.Q)
    (a : Addr) (v : Old) (Y : Set Old) :=
  ∃ f : Port, StrictMono (fun i => rowIndex (f i)) ∧ Function.Injective (oldAddr m a f) ∧
    back P t m a v f ∈ S ∧ ¬∃ w∈Y, ∀ i, w (f i)=v (f i)

def tripleBreak (Y : Set Old) :=
  ∃ b∈Y, ∃ c∈Y, ∃ d∈Y, mix b c d ∉ Y ∧ b≠c ∧ b≠d ∧ c≠d

/-- Handle repetitions among the four slots. A missing pair always
has an actual increasing, physically distinct selector. -/
theorem lift_pairs (act : Staged.active P t m a v)
    (prev : prior (view P S) t m a v = true)
    (coh : ∀ w ∈ Y, Consistent (extendAddr m a) w)
    (complete : ¬hole P S t m a v Y) : pairwise Y v := by
  let addr := extendAddr m a
  have ordered (i j : Field) (lt : rowIndex i < rowIndex j) (ne : addr i ≠ addr j) :
      ∃ w ∈ Y, w i=v i ∧ w j=v j := by
    let f : Port := ![i,j]
    have inc : StrictMono (fun k => rowIndex (f k)) := by
      intro p q b
      fin_cases p <;> fin_cases q
      · exact False.elim (lt_irrefl _ b)
      · exact lt
      · exact False.elim ((by decide : ¬ (1 : Fin 2) < 0) b)
      · exact False.elim (lt_irrefl _ b)
    have inj : Function.Injective (oldAddr m a f) := by
      intro p q eq
      fin_cases p <;> fin_cases q
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      · rfl
    have accepted : back P t m a v f ∈ S :=
      (Backward.see _ _ _ _ _ _).mp (NativeJoin.prior_at prev f inc inj)
    have ex : ∃ w∈Y, ∀ i, w (f i)=v (f i) :=
      Classical.byContradiction fun h => complete ⟨f,inc,inj,accepted,h⟩
    obtain ⟨w,ok,e⟩ := ex
    exact ⟨w,ok,e 0,e 1⟩
  have distinct (i j : Field) (ne : addr i ≠ addr j) :
      ∃ w ∈ Y, w i=v i ∧ w j=v j := by
    rcases lt_trichotomy (rowIndex i) (rowIndex j) with l|e|l
    · exact ordered i j l ne
    · have h : ∀ i j : Field, rowIndex i = rowIndex j → i=j := by decide
      exact (ne (congrArg addr (h i j e))).elim
    · obtain ⟨w,p,x,y⟩ := ordered j i l (Ne.symm ne)
      exact ⟨w,p,y,x⟩
  intro i j
  by_cases eq : addr i=addr j
  · have other : ∃ k : Field, addr i ≠ addr k := by
      by_cases h : addr i=addr (.inl 0)
      · refine ⟨.inl 1,fun bad => ?_⟩
        exact (by decide : (0:Fin 2) ≠ 1) ((distinctB_correct a).mp act.2.2.1 (h.symm.trans bad))
      · exact ⟨.inl 0,h⟩
    obtain ⟨k,ne⟩ := other
    obtain ⟨w,e,wit,_⟩ := distinct i k ne
    have cv := (consistentB_correct _ _).mp act.2.2.2
    exact ⟨w,e,wit,(coh w e i j eq).symm.trans (wit.trans (cv i j eq))⟩
  · exact distinct i j eq

def initialOK (P : Packet) (S : Set Bits) :=
  ∀ (r : Bits) (a : Addr), r ∈ Stop.positive P →
    decodeTrialBits (k:=2) P.w P.state r = some (.initial a) →
    distinctB a = true →
    query P.D P.w 0 (viewMeta P.cfg) a (Staged.initial P a) ∈ S

/-- A whole active old row, and every pool of completions is tested
against that SAME row. Sound here only means successor membership.
It does not require, or assert, real reachability. -/
def obstacle (P : Packet) (S : Set Bits) : Prop :=
  ∃ (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old),
    r ∈ Stop.positive P ∧
    decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v) ∧
    Staged.active P t m a v ∧ prior (view P S) t m a v=true ∧ out P t m a v∉S ∧
    ∀ Y : Set Old, (∀ w ∈ Y, Consistent (extendAddr m a) w) →
      (∀ w ∈ Y, out P t m a w ∈ S) →
      hole P S t m a v Y ∨ tripleBreak Y

theorem detect (init : initialOK P S) : ¬stable P S ↔ obstacle P S := by
  constructor
  · intro bad
    have ex : ∃ z, Forced P S z ∧ z∉S := by
      by_contra! all
      exact bad (fun z h => all z h)
    obtain ⟨z,row,no⟩ := ex
    cases row with
    | seed r a ok dec p => exact (no (init _ _ ok dec p)).elim
    | step r t m a v ok dec act prev =>
      refine ⟨r,t,m,a,v,ok,dec,act,prev,no,?_⟩
      intro Y eq good
      by_cases openPair : hole P S t m a v Y
      · exact Or.inl openPair
      · exact Or.inr (fork (lift_pairs act prev eq openPair) (fun h => no (good v h)))
  · rintro ⟨r,t,m,a,v,ok,dec,act,prev,no,_⟩ st
    exact no (st (Forced.step r t m a v ok dec act prev))

theorem lock_obstruction {j : ℕ} {M : TM j} {x : Qualified M} {τ B : ℕ}
    {G : RawCircuit} (lock : Lock M x τ B)
    (wf : G.WellFormed (width (packet M x).w))
    (price : penalty (length M x) G.encode.length ≤ B)
    (init : initialOK (packet M x) (allowed G))
    (stop : Origin.fake M x τ ∉ allowed G) :
    obstacle (packet M x) (allowed G) := by
  apply (detect init).mp
  intro h
  have ok : candidate (packet M x) G :=
    ⟨wf,by rw [←Backward.encoded]; exact (Origin.reference _ _).mp h⟩
  exact stop (lock.pair _ ok price)

end
end CoastlineQ.Own.WeaveCut
#print axioms CoastlineQ.Own.WeaveCut.lift_pairs
#print axioms CoastlineQ.Own.WeaveCut.detect
#print axioms CoastlineQ.Own.WeaveCut.lock_obstruction

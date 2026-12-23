import QuantAnchors
import QuantTight

/-! No overhead at all for an existing one-output raw circuit. The
same initial and forbidden row work before choosing the circuit and
before seeing the third row. The existentially chosen observable must
still be common to all third rows. -/
namespace CoastlineQ.Quant.Binary
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {P : Packet} {C : RawCircuit} {n : ℕ} {φ : Bits → Bool}

def observe (C : RawCircuit) (x : Bits) := (C.eval? x).getD false

def works (P : Packet) (n : ℕ) :=
  ∃ C, within P.w n C ∧ ∀ r∈rows P, clears P.D P.w P.d P.cfg P.state C r

theorem proof_iff : works P n ↔ simultaneous P.D P.w P.d n P.cfg P.state := by
  exact ⟨fun ⟨C,h,p⟩ => ⟨C,h,fun r m => p r ((words_iff _ _).mp m)⟩,
    fun ⟨C,h,p⟩ => ⟨C,h,fun r m => p r ((words_iff _ _).mpr m)⟩⟩

theorem initial_valid (A : Anchors P)
    (ok : clears P.D P.w P.d P.cfg P.state C A.initRow) : C.WellFormed (width P.w) := by
  have first := (A.force (observe C)).mp ok
  rw [observe] at first
  rw [←A.initWidth,←RawCircuit.eval?_isSome_iff_internal]
  cases h : C.eval? A.initQuery with
  | none => rw [h] at first;contradiction
  | some b => rfl

theorem actual (D : TMDesc) : Certified D ↔ works (actualPacket D) (N D) := by
  constructor
  · rintro ⟨C,len,good⟩
    obtain ⟨A⟩ := actualAnchors D
    exact ⟨C,⟨initial_valid A (good _ A.initial),len⟩,good⟩
  · exact fun ⟨C,u,t⟩ => ⟨C,u.2,t⟩

theorem byPolarity {s : Finset Bool}
    (ok : ∀ x : Bits, x.length=width P.w → observe C x=value φ s x) (r : Bits) :
    clears P.D P.w P.d P.cfg P.state C r ↔ yes P φ r s := by
  have eq : invariantOfCode (k:=2) P.D P.w C=reader P φ s := by
    funext t m a v
    exact ok _ (fixed m a v)
  rw [clears,eq]
  rfl

theorem original (C : RawCircuit) (r : Bits) :
    clears P.D P.w P.d P.cfg P.state C r ↔ yes P (observe C) r {true} := by
  apply byPolarity
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [value_iff,Finset.mem_singleton]

theorem assign (c : within P.w n C) (s : Finset Bool) :
    ∃ D, within P.w n D ∧ D.encode.length≤C.encode.length ∧
      ∀ r : Bits, clears P.D P.w P.d P.cfg P.state D r ↔ yes P (observe C) r s := by
  let f := fun b : Bool => decide (b∈s)
  obtain ⟨D,w,l,h⟩ := Invert.relabel (by unfold width;omega) c.1 f
  refine ⟨D,⟨w,l.trans c.2⟩,l,byPolarity ?_⟩
  intro x hx
  rw [observe,h x hx]
  apply Bool.eq_iff_iff.mpr
  rw [value_iff]
  exact decide_eq_true_iff

theorem fixed (A : Anchors P) (u : within P.w n C)
    (h : A.cover (observe C)) :
    ∃ D, within P.w n D ∧ D.encode.length≤C.encode.length ∧
      ∀ r∈rows P, clears P.D P.w P.d P.cfg P.state D r := by
  obtain ⟨D,w,c,p⟩ := assign (P:=P) u (A.normal (observe C))
  exact ⟨D,w,c,fun r l => (p r).mpr ((A.fixed _).mp h r l)⟩

theorem exchange (A : Anchors P) :
    works P n ↔ ∃ C, within P.w n C ∧
      ∀ r∈rows P, ∃ s : Finset Bool,
        yes P (observe C) A.initRow s ∧ yes P (observe C) A.stopRow s ∧
        yes P (observe C) r s := by
  constructor
  · rintro ⟨C,w,h⟩
    exact ⟨C,w,fun r l => ⟨{true},(original _ _).mp (h _ A.initial),
      (original _ _).mp (h _ A.terminal),(original _ _).mp (h r l)⟩⟩
  · rintro ⟨C,w,m⟩
    obtain ⟨D,u,_,k⟩ := fixed A w m
    exact ⟨D,u,k⟩

theorem exact_native (D : TMDesc) :
    ∃ A : Anchors (actualPacket D), Certified D ↔
      ∃ C, within (wires D) (N D) C ∧ A.cover (observe C) := by
  obtain ⟨A⟩ := actualAnchors D
  exact ⟨A,(actual D).trans (exchange A)⟩

/-- The pole pair is the same for every candidate. Refuting every
polarity of a fixed candidate requires at most one additional row. -/
theorem no (A : Anchors P) (h : ¬works P n) :
    ∀ C, within P.w n C → ∃ r∈rows P, ∀ s : Finset Bool,
       yes P (observe C) A.initRow s →
       yes P (observe C) A.stopRow s → ¬yes P (observe C) r s := by
  intro C p
  apply A.defeat
  intro q
  exact h ((exchange A).mpr ⟨C,p,(A.equivalent _).mp q⟩)

theorem triple : works P n ↔ ∃ C, within P.w n C ∧
    Horn.samples (yes P (observe C)) (rows P) 3 := by
  constructor
  · rintro ⟨C,w,h⟩
    exact ⟨C,w,fun T u _ => ⟨{true},fun r l => (original C _).mp (h r (u _ l))⟩⟩
  · rintro ⟨C,w,samples⟩
    have model := (helly P (observe C)).mpr
      (by rw [Fintype.card_bool];exact samples)
    obtain ⟨s,h⟩ := model
    rw [union] at h
    obtain ⟨D,v,_,e⟩ := assign (P:=P) w s
    exact ⟨D,v,fun r l => (e _).mpr (h r l)⟩

theorem coincidence {ψ : Bits → Bool}
    (g : ∀ x : Bits, x.length=width P.w → φ x=ψ x) (r : Bits) (s : Finset Bool) :
    yes P φ r s ↔ yes P ψ r s := by
  have e : reader P φ s=reader P ψ s := by
    funext t m a v
    apply Bool.eq_iff_iff.mpr
    rw [read,read,g _ (KnotRoundTrip.Next.Coast.Native.fixed _ _ _)]
  rw [same,same P ψ,e]

/-- The sharp two-label failure occurs at a real cost of 143 bits,
well under the budget of the same packet. -/
theorem tight_priced :
    ∃ C : RawCircuit, within Tight.P.w 16 C ∧ C.encode.length=143 ∧
      Horn.samples (yes Tight.P (observe C)) (rows Tight.P) 2 ∧
      ¬Horn.samples (yes Tight.P (observe C)) (rows Tight.P) 3 ∧ works Tight.P 16 := by
  obtain ⟨C,w,l,h⟩ := Invert.bit (W:=width Tight.P.w) 68 (by change 68<7*35+6;decide)
  have e : yes Tight.P (observe C)=yes Tight.P Tight.φ :=
    funext fun r => funext fun s => propext (coincidence h r s)
  have well : within Tight.P.w 16 C := ⟨w,by rw [l];decide⟩
  refine ⟨C,well,l,?_⟩
  rw [e,Tight.cutoff,Tight.cutoff]
  have lengths := Tight.tight
  have paid := lengths.2.2.2.2.2.1
  have good : (Neighbor.code 35).WellFormed (width Tight.P.w) := by
    have codec : TrialCodecCovers (k:=2) 1 0 Tight.P.w Tight.P.state := by
      refine trialCodecCovers_of_state_and_width Tight.P.state
        (fun x : Tight.P.D.toTM.Q => x.val) ?_ ?_ (by change 1+0<2^35;decide)
      · intro q
        change Neighbor.state false q.val=some q
        rw [Neighbor.state,dite_eq_left (show q.val<5 from q.isLt)]
        exact congrArg some (Fin.ext rfl)
      · intro q
        exact (show q.val<5 from q.isLt).trans_le (by change 5≤2^35;decide)
    obtain ⟨A⟩ := anchors Tight.P codec
    exact initial_valid A (paid _ A.initial)
  exact ⟨le_rfl,by decide,Neighbor.code 35,
    ⟨good,by rw [Neighbor.contrast.1];decide⟩,paid⟩

end
end CoastlineQ.Quant.Binary
#print axioms CoastlineQ.Quant.Binary.exact_native
#print axioms CoastlineQ.Quant.Binary.no
#print axioms CoastlineQ.Quant.Binary.triple
#print axioms CoastlineQ.Quant.Binary.tight_priced

import OriginBridge
import OriginMask

/-! Charge only genuine representable, distinct, pre-halt word positions. An arbitrary Boolean value elsewhere has zero cost in the deletion count. Valid old pairs of every active row belong to this domain. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open PNPBlueprint.FixedAlternation
variable {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}

def active (P : Packet) (z : Bits) :=
  ∃ (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (w : Ink),
    NativeFits P.w t m a ∧ t<P.d ∧ m.state≠P.D.toTM.qhalt ∧
      Function.Injective a ∧ z=query P.D P.w t m a w
theorem sized (v : active P z) : z.length=width P.w := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := v
  exact KnotRoundTrip.Next.Coast.Native.fixed _ _ _
theorem old_active (d : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (g : Staged.active P t m a v) (f : Port) (s : distinctB (oldAddr m a f)=true) :
    active P (back P t m a v f) := by
  obtain ⟨u,w⟩ := Early.oldFits (P:=P) d
  refine ⟨t,m,oldAddr m a f,fun i => v (f i),⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,?_⟩,
    g.1,g.2.1,(distinctB_correct _).mp s,rfl⟩
  intro i;unfold oldAddr
  cases f i with
  | inl k => exact u.2.2.2.2 k
  | inr k => cases k
             · exact w.2.2.2.2 0
             · exact w.2.2.2.2 1

theorem uses (l : ∀ z, active P z → z∈A → z∈B) : H P A⊆H P B := by
  intro y e
  change Forced P A y at e
  cases e with
  | seed r a q d t => exact Forced.seed r a q d t
  | step r t m a v p d k u =>
    exact Forced.step r t m a v p d k
      (change_prior u (fun f q => l _ (old_active d k f q)))
theorem live_real (c : Stop.Codec P) (g : Negative P.D P.w P.d P.cfg)
    (p : active P z) : z∈minimum P ↔ real P z := by
  refine ⟨fun u => ?_,genuine c g⟩
  obtain ⟨t,m,a,v,d,l,k,h,rfl⟩ := p
  exact ⟨t,m,a,v,d,l.le,k,h,rfl,actual g d u⟩

variable {j : ℕ} {M : TM j} {x : Qualified M}
theorem target (M : TM j) (x : Qualified M) (l : Time.ready j M≤length M x)
    (h : t<(packet M x).d) : active (packet M x) (fake M x t) :=
  ⟨t,Park.header M,high (verdictAddr j),ink,Time.fits M x l t h,h,
    (laws M).liveHi,Instant.distinct _,rfl⟩

def lost (P : Packet) (A T : Set Bits) :=
  (words (width P.w)).filter (fun z => active P z ∧ z∈A ∧ z∉T)
theorem mem_lost {T : Set Bits} :
    z∈lost P A T ↔ active P z ∧ z∈A ∧ z∉T := by
  rw [lost,Finset.mem_filter]
  exact and_iff_right_of_imp (fun h => (words_iff _ _).mpr (sized h.1))
theorem keep (a : stable P A) (b : stable P B) : stable P (remove A (lost P A B)) := by
  have h : H P (remove A (lost P A B))⊆H P B := by
    refine uses fun z l p => ?_
    exact Classical.byContradiction fun k => p.2 (mem_lost.mpr ⟨l,p.1,k⟩)
  intro y v
  have q : y∈B := b (h v)
  have i : remove A (lost P A B)⊆A := fun _ u => u.1
  exact ⟨a (mono P i v),fun n => (mem_lost.mp n).2.2 q⟩
theorem difference {C : RawCircuit} (a : candidate P C) (b : stable P B) :
    ∃ G : RawCircuit, candidate P G ∧
      G.encode.length≤deletionCost P C (lost P (allowed C) B).card ∧
      ∀ z, active P z → (z∈allowed G ↔ z∈allowed C ∧ z∈B) := by
  obtain ⟨G,w,c,h⟩ := compile a.1 (fun _ e => sized (mem_lost.mp e).1) (keep (law a) b)
  refine ⟨G,w,c,fun z f => ?_⟩
  rw [h z (sized f)]
  simp only [remove,Set.mem_ofPred_eq,mem_lost]
  tauto
theorem false_only (c : Stop.Codec P) (g : Negative P.D P.w P.d P.cfg)
    (b : stable P B) (w : z∈lost P A B) : active P z ∧ ¬real P z := by
  obtain ⟨v,_,t⟩ := mem_lost.mp w
  exact ⟨v,fun h => t (((live_real c g v).mpr h) _ b)⟩

end
end CoastlineQ.Own.Origin

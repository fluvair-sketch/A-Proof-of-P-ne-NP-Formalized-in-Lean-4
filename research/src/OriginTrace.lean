import OriginLayers
import OwnReach

/-! At depth greater than the physical time, the membership test on every fitted live pair is exactly the deterministic trace, at the same packet and the same time. The finite trace table is used for semantic comparison, without assuming a short implementation. -/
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

variable {m : Meta P.D.toTM.Q} {a : Addr} {v : Ink}

theorem safe (g : Negative P.D P.w P.d P.cfg) : bounded P := by
  obtain ⟨b,_,d⟩ := g.space
  exact lt_of_le_of_lt (Nat.le_add_left _ _) d
theorem actual (g : Negative P.D P.w P.d P.cfg) (f : NativeFits P.w t m a)
    (u : query P.D P.w t m a v∈minimum P) : ActualTraceInv P.D.toTM P.cfg t m a v := by
  obtain ⟨C,p,_,_,e⟩ := Time.lookup P g
  have k : stable P (allowed C) := (reference P _).mpr (by rw [Backward.encoded];exact p.2)
  exact (e t m a v f).mp (u _ k)

theorem forced (c : Stop.Codec P) (g : Negative P.D P.w P.d P.cfg)
    (f : NativeFits P.w t m a) (within : t≤P.d)
    (l : m.state≠P.D.toTM.qhalt) (i : Function.Injective a)
    (u : ActualTraceInv P.D.toTM P.cfg t m a v) :
    query P.D P.w t m a v∈minimum P := by
  obtain ⟨b,p,rfl,h⟩ := u
  have e : v=(fun i => viewCell b (a i)) := funext h
  subst v
  exact (Backward.see _ _ _ _ _ _).mp
    (Reach.forced c g.space ((reference _ _).mp (min_closed P))
      ((probeExact_iff _ _ _ _).mp p) within l a i f.2.2.2.2)

theorem recovered (c : Stop.Codec P) (g : Negative P.D P.w P.d P.cfg)
    (f : NativeFits P.w t m a) (within : t≤P.d) (l : m.state≠P.D.toTM.qhalt)
    (i : Function.Injective a) (s : stable P A) (d : t<h) :
    query P.D P.w t m a v∈layer P A h ↔ ActualTraceInv P.D.toTM P.cfg t m a v := by
  rw [precisely (safe g) s (show degree P (query P.D P.w t m a v)<h by rw [time P f.1];exact d)]
  exact ⟨actual g f,forced c g f within l i⟩

theorem one_source (g : Negative P.D P.w P.d P.cfg)
    {u : Old} (e : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a u))
    (active : Staged.active P t m a u) (d : t<h)
    (prev : prior (view P (layer P A h)) t m a u=true) :
    ∃ b, P.D.toTM.reachesIn t P.cfg b ∧ m=viewMeta b ∧
      ∀ i, u i=viewCell b (extendAddr m a i) := by
  obtain ⟨v,w⟩ := Early.oldFits (P:=P) e
  have get (a' : Addr) (v' : Ink) (f : NativeFits P.w t m a')
      (p : view P (layer P A h) t m a' v'=true) :
      ActualTraceInv P.D.toTM P.cfg t m a' v' :=
    actual g f (grounded (safe g) ((Backward.see _ _ _ _ _ _).mp p)
      (by rw [time P f.1];exact d))
  obtain ⟨b,s,l,q⟩ := get _ _ v (NativeJoin.prior_at prev Sum.inl
    (fun _ _ z => z) ((distinctB_correct _).mp active.2.2.1))
  obtain ⟨b',s',_,q'⟩ := get _ _ w (NativeJoin.heads_available prev)
  have y : b'=b := Option.some.inj (s'.symm.trans s)
  subst b'
  refine ⟨b,(probeExact_iff _ _ _ _).mp s,l,?_⟩
  rintro (i|j)
  · exact q i
  cases j
  · exact q' 0
  · exact q' 1

end
end CoastlineQ.Own.Origin

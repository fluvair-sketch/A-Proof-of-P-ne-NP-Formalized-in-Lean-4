import QuantStopRules
import QuantStopCodec

/-! The final-step split uses the original address-1 condition.
For a globally valid raw label predicate, commitment at a last
transition follows from its *other*, appropriately encoded FORBID
row. Conversely, take the intersection of arbitrary local models
and replace only the answers at the halt state. -/
namespace CoastlineQ.Quant.Stop
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open NativeJoin (prior Loc Old)
open scoped Classical
noncomputable section
variable {α : Type} {P : Packet} {φ : Bits → α} {s b : Finset α}

theorem actual (codec : Codec P) (ok : ∀ r∈rows P, yes P φ r s) :
    ∀ i, good P φ s i := by
  intro i
  refine ⟨fun r h => ok r h.1,?_⟩
  rintro j m a v ⟨⟨r,l,dec⟩,step,stop⟩ _ prev
  have t := (CoastlineQ.Quant.same P φ s r).mp (ok _ l)
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at t
  have post := (transition P _ _ _ _ _).mp t step prev
  exact terminal (P:=P) codec (value φ s) ok (Nat.succ_le_of_lt step.1) stop
    step.2.2.1 (closureBound dec) post

theorem restriction {i} (le : b⊆s) (x : blocks P φ s i) : blocks P φ b i :=
  fun j m a v event eq past => x j m a v event eq (monotone _ _ le _ _ _ _ past)

/-- A common positive support chosen before naming the exit key. -/
theorem support [Fintype α] (P : Packet) (φ : Bits → α) (start : safeStart P) :
    ∃ (T : Finset Bits) (least : Finset α), Horn.core (yes P φ) (positive P) T least ∧
    T.card≤Fintype.card α ∧
    ((∃ b, valid P φ b) ↔
      ∀ i∈exits P.D.toTM, ∃ s, Horn.obey (yes P φ) T s ∧ blocks P φ s i) := by
  obtain ⟨T,u,k⟩ := Horn.least (grows P φ)
  refine ⟨T,u,k,k.1.2.1.trans (Finset.card_le_univ _),?_⟩
  constructor
  · rintro ⟨b,h⟩ i hi
    obtain ⟨inner,out⟩ := sound P φ h
    exact ⟨b,fun r m => inner _ (k.1.1 r m),out _ hi⟩
  · intro each
    refine ⟨u,whole P φ start k.2 ?_⟩
    intro i hi
    obtain ⟨b,p,f⟩ := each i hi
    exact restriction (k.1.2.2 _ p) f

def alphabet (P : Packet) (φ : Bits → α) := (words (width P.w)).image φ

theorem top (P : Packet) (φ : Bits → α) : inductiveOn P φ (alphabet P φ) := by
  have always (t m a v) : reader P φ (alphabet P φ) t m a v=true := by
    rw [read]
    exact Finset.mem_image.mpr ⟨_,(words_iff _ _).mpr (fixed _ _ _),rfl⟩
  intro r hr
  have g := hr.2
  rw [CoastlineQ.Quant.same,testTrialBits]
  unfold interior at g
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [d] at g
    cases z with
    | forbid => exact g.elim
    | initial => simp [testTrial,always]
    | closure t m a v => exact (transition _ _ _ _ _ _).mpr fun _ _ => always _ _ _ _

def meetAll (P : Packet) (φ : Bits → α) (F : QuantOrigin.Key P.D.toTM → Finset α) :=
  (alphabet P φ).filter fun x => ∀ i∈exits P.D.toTM, x∈F i

theorem intersect (start : safeStart P) (F : QuantOrigin.Key P.D.toTM → Finset α)
    (each : ∀ i∈exits P.D.toTM, good P φ (F i) i) :
    valid P φ (meetAll P φ F) := by
  have le (i) (h : i∈exits P.D.toTM) : meetAll P φ F ⊆ F i :=
    fun _ m => (Finset.mem_filter.mp m).2 i h
  refine whole P φ start ?_ (fun i h => restriction (le i h) (each i h).2)
  intro r m
  by_contra no
  obtain ⟨x,fresh,force⟩ := grows P φ r m _ no
  exact fresh (Finset.mem_filter.mpr
    ⟨force _ (Finset.filter_subset _ _) (top P φ _ m),
      fun i h => force _ (le i h) ((each i h).1 _ m)⟩)

theorem exchange (P : Packet) (φ : Bits → α) (start : safeStart P) :
    (∃ s, valid P φ s) ↔ ∀ i∈exits P.D.toTM, ∃ s, good P φ s i := by
  constructor
  · rintro ⟨b,h⟩ i hi
    exact ⟨b,(sound _ _ h).1,(sound _ _ h).2 i hi⟩
  · intro each
    have chooseOne (i) : ∃ s, i∈exits P.D.toTM → good P φ s i := by
      by_cases m : i∈exits P.D.toTM
      · obtain ⟨s,h⟩ := each i m
        exact ⟨s,fun _ => h⟩
      · exact ⟨∅,fun h => (m h).elim⟩
    choose F h using chooseOne
    exact ⟨_,intersect start F h⟩

theorem from_full (codec : Codec P) (ok : coherent P φ) :
    ∀ i∈exits P.D.toTM, ∃ s, good P φ s i := by
  unfold coherent Horn.solves at ok
  rw [union] at ok
  obtain ⟨s,t⟩ := ok
  exact fun i _ => ⟨s,actual codec t i⟩

end
end CoastlineQ.Quant.Stop
#print axioms CoastlineQ.Quant.Stop.actual
#print axioms CoastlineQ.Quant.Stop.exchange
#print axioms CoastlineQ.Quant.Stop.support

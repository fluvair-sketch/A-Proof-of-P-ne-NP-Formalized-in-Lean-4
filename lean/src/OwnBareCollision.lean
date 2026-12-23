import OwnBareBoard

/-! Two simultaneous obligations at an unread position.
On the neighbor, the only valid objection names its own edge.
On the center, that very objection passes. The universal responder
would thereby certify the center on all the original rows. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits clears decodeTrialBits distinctB_correct)
open Quant
open Needle (Probe)
open scoped Classical
noncomputable section

variable {j k i t pad : ℕ} {A : TM j} {B : RawCircuit} {D : Finset ℕ}
  {site : ℕ → ℕ} {G : ℕ → RawCircuit} {row : ℕ → Bits} {σ : Type} {P : Probe σ Bits}
  {F : Bits → Bits}

theorem center_pass {r : Bits} (off : Controls (Select.packet A pad) (fun _ => False) B)
    (edge : Slice.Decoded (Select.packet A pad) t r) :
    Shore.rawTest (Shore.page A pad) B.encode r=[true] := by
  obtain ⟨m,a,v,d⟩ := edge
  rw [Shore.worker]
  apply congrArg (fun b : Bool => [b])
  change Coast.Native.testTrialBits (Select.packet A pad).D.toTM (Select.packet A pad).cfg
    (Select.packet A pad).d (Select.packet A pad).w (Select.packet A pad).state
    (inv (Select.packet A pad) B) r=true
  rw [Coast.Native.testTrialBits_valid _ _ _ _ _ _ _ _ d]
  apply (Stop.transition _ _ _ _ _ _).mpr
  intro act before
  have old := NativeJoin.prior_at before Sum.inl (fun _ _ e => e)
    ((distinctB_correct _).mp act.2.2.1)
  exact ((unclip off t m a _ (Stop.closureBound d)).mp old).elim

namespace Data
variable (d : Data A pad D B site G row)
include d

theorem hit (u : i∈D) (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F) :
    F (pair (Shore.page A pad) (G i).encode)=row i := by
  have ok : Shore.page A pad∈Shore.dom := NativeSafety.uniformCompactDomain_own A pad
  have item := d.one i u
  have fail : ¬Coast.Good Shore.body Shore.width (Shore.page A pad) (G i).encode :=
    fun all => (item.2.2.2.1 _).mpr rfl ((Shore.applies _ _ _).mp (all _ item.2.2.1)).2
  have chosen := (audit _ ok _).mp fail
  exact (item.2.2.2.1 _).mp (fun pass => chosen.2 ((Shore.applies _ _ _).mpr ⟨ok,pass⟩))

theorem same (u : i∈D)
    (atBase : P.answer B.encode t=some (F (pair (Shore.page A pad) B.encode)))
    (atI : P.answer (G i).encode k=some (F (pair (Shore.page A pad) (G i).encode)))
    (gap : site i∉P.used B.encode t) :
    F (pair (Shore.page A pad) B.encode)=F (pair (Shore.page A pad) (G i).encode) := by
  have tied := (d.family.equal (P:=P) u gap).trans atBase
  exact Option.some.inj ((P.frozen tied (le_max_left t k)).symm.trans
    (P.frozen atI (le_max_right t k)))

theorem certificate (u : i∈D)
    (accept : Shore.rawTest (Shore.page A pad) B.encode (row i)=[true])
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (eq : F (pair (Shore.page A pad) B.encode)=F (pair (Shore.page A pad) (G i).encode)) :
    Valid (Shore.page A pad) B.encode ∧ Shore.page A pad∈Shore.Q := by
  have ok : Shore.page A pad∈Shore.dom := NativeSafety.uniformCompactDomain_own A pad
  have all : Coast.Good Shore.body Shore.width (Shore.page A pad) B.encode := by
    by_contra fail
    have missing := (audit _ ok _).mp fail
    have forced := eq.trans (d.hit u audit)
    apply missing.2
    rw [forced]
    exact (Shore.applies _ _ _).mpr ⟨ok,accept⟩
  exact ⟨⟨ok,d.formed.2,all⟩,(Shore.original _).mpr ⟨ok,_,d.formed.2,all⟩⟩

theorem cross (u : i∈D) (off : Controls (Select.packet A pad) (fun _ => False) B)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (atBase : P.answer B.encode t=some (F (pair (Shore.page A pad) B.encode)))
    (atI : P.answer (G i).encode k=some (F (pair (Shore.page A pad) (G i).encode)))
    (gap : site i∉P.used B.encode t) :
    Valid (Shore.page A pad) B.encode ∧ Shore.page A pad∈Shore.Q :=
  d.certificate u (center_pass off (d.one i u).2.2.2.2) audit (d.same u atBase atI gap)

theorem covers (negative : Shore.page A pad∉Shore.Q)
    (off : Controls (Select.packet A pad) (fun _ => False) B)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (atBase : P.answer B.encode t=some (F (pair (Shore.page A pad) B.encode)))
    (answers : ∀ i∈D, ∃ k, P.answer (G i).encode k=some (F (pair (Shore.page A pad) (G i).encode))) :
    D.image site⊆P.used B.encode t ∧ D.card≤t := by
  have sub : D.image site⊆P.used B.encode t := by
    intro a h
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,z⟩ := answers i m
    exact Classical.byContradiction fun no => negative (d.cross m off audit atBase z no).2
  have size := (Finset.card_le_card sub).trans (P.size _ _)
  rw [Finset.card_image_of_injOn d.family.inj] at size
  exact ⟨sub,size⟩

end Data
end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.Data.same
#print axioms CoastlineQ.Own.Bare.Data.certificate
#print axioms CoastlineQ.Own.Bare.Data.cross
#print axioms CoastlineQ.Own.Bare.Data.covers

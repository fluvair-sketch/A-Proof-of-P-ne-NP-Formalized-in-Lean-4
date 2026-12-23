import OwnPatch
import OwnConeWindow
import OwnLineage

/-! End-to-end local deletion with an actual charge. Agreement
on typed words is extended to every original decoded row via
the same low-bit projection used by the native format. -/
namespace CoastlineQ.Own.Box
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section

variable {P : Packet} {C G : RawCircuit} {b h : ℕ} {R : ℕ → Bits → Prop}

def reads (P : Packet) (G : RawCircuit) (S : Set Bits) :=
  ∀ t m a v, NativeFits P.w t m a → (inv P G t m a v=true ↔ query P.D P.w t m a v∈S)

theorem closed_of_fit {S : Set Bits} (e : reads P G S) (ok : closed P (view P S)) :
    closed P (inv P G) := by
  have same : Stop.agree P (inv P G) (view P S) := by
    intro t m a v bounds
    have small (k) : Stop.clip P.w k<2^P.w := by
      rw [Stop.clip,Nat.fromBits_toBits_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have fit : NativeFits P.w (Stop.clip P.w t) (Stop.project P.w m) a :=
      ⟨small t,small _,small _,small _,bounds⟩
    have h := e _ _ _ v fit
    change Binary.observe G (query _ _ _ _ _ _)=true ↔ _ at h
    erw [Stop.sameQuery] at h
    apply Bool.eq_iff_iff.mpr
    rw [see]
    exact h
  exact fun r m => (Stop.test_eq same r).mpr (ok r m)

theorem add (wf : C.WellFormed (width P.w))
    (rule : Bus.Calc (Bus.panel P.D P.w) [] b
      (fun x => ∀ k≤h, R k (label x) → label x∈layer P (allowed C) k)) :
    ∃ G, G.WellFormed (width P.w) ∧ G.length≤C.length+b+2 ∧
      reads P G (trim P (allowed C) R h) := by
  obtain ⟨E,e,u⟩ := rule.make (Bus.initial _)
  obtain ⟨F,f,t,v⟩ := Bus.output e.top u
  obtain ⟨D,g,l,q⟩ := Raw.conjunction wf f
  have cost := e.fee
  rw [List.length_nil] at cost
  refine ⟨D,g,by omega,fun i m a data fit => ?_⟩
  let x : Bus.Reading P.D P.w := ⟨i,m,a,data,fit⟩
  have w : (label x).length=width P.w := fixed _ _ _
  have value := v x
  change F.eval? (label x)=_ at value
  change Binary.observe D (label x)=true ↔ label x∈trim _ _ _ _
  rw [q _ w,Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  change (F.eval? (label x)).getD false=true ↔ _
  rw [value,Option.getD_some]
  exact (show ∀ {p : Prop} {d : Decidable p}, @decide p d=true ↔ p from
    fun {_ _} => decide_eq_true_iff)

theorem implement (ok : candidate P C) (loc : follows P (allowed C) R)
    (rule : Bus.Calc (Bus.panel P.D P.w) [] b
      (fun x => ∀ k≤h, R k (label x) → label x∈layer P (allowed C) k)) :
    ∃ G, candidate P G ∧ G.length≤C.length+b+2 ∧ reads P G (trim P (allowed C) R h) := by
  obtain ⟨G,w,l,u⟩ := add (P:=P) ok.1 rule
  have valid := stable h (P:=P) (by rw [encoded];exact ok.2) loc
  exact ⟨G,⟨w,closed_of_fit u valid⟩,l,u⟩

variable {j : ℕ} (A : TM j) (x : Qualified A) (τ H : ℕ)
def price (H : ℕ) := cost (packet A x).D (packet A x).w (Cone.base j) H

theorem single (ok : candidate (packet A x) C) (pin : Cone.pinned A x C) :
    ∃ G, candidate (packet A x) G ∧ G.length≤C.length+price A x H ∧
      reads (packet A x) G (trim (packet A x) (allowed C) (Cone.region A x τ H) H) := by
  let Y := {z | ∀ k≤H, Cone.region A x τ H k z → z∈layer (packet A x) (allowed C) k}
  have v := guard A x τ H Y
  have proof := implement (b:=price A x H-2) (h:=H) ok (Cone.follows A x τ H C pin)
  have small : 2≤price A x H := (by decide : 2≤3).trans (Nat.le_add_left ..)
  obtain ⟨G,a,b,c⟩ := proof (by
    apply v.adjust le_rfl
    intro y
    exact ⟨fun e k l whereAt => e (Cone.subset A x τ H k _ whereAt) k l whereAt,
      fun e _ => e⟩)
  exact ⟨G,a,by omega,c⟩

theorem many (W : Finset ℕ) (ok : candidate (packet A x) C) (pin : Cone.pinned A x C) :
    ∃ G, candidate (packet A x) G ∧ G.length≤C.length+W.card*price A x (2*H)+3 ∧
      reads (packet A x) G (trim (packet A x) (allowed C) (Cone.windows A x W H) H) := by
  let Y := {z | ∀ k≤H, Cone.windows A x W H k z → z∈layer (packet A x) (allowed C) k}
  let V := price A x (2*H)
  let L := (V-2+1)*W.toList.length+1
  have v := Bus.all (P:=fun s (e : Bus.Reading (packet A x).D (packet A x).w) =>
    label e∈Cone.pool A x (s+H) (2*H) → label e∈Y)
    W.toList (fun s _ => guard A x (s+H) (2*H) Y)
  have proof := implement (b:=L) (h:=H) ok (Cone.windows_follows A x H W C pin)
  obtain ⟨G,g,l,k⟩ := proof (by
    apply v.adjust le_rfl
    intro y
    constructor
    · intro e i small near
      obtain ⟨s,m,h⟩ := near
      have z := Cone.band_subset A x s H ((Cone.mem_band A x s H).mpr ⟨i,h⟩)
      exact e s (Finset.mem_toList.mpr m) z i small ⟨s,m,h⟩
    exact fun e _ _ _ => e)
  have z : 2≤V := (by decide : 2≤3).trans (Nat.le_add_left ..)
  have bound := Nat.mul_le_mul_right W.card (by omega : V-2+1≤V)
  rw [Nat.mul_comm V] at bound
  unfold L at l
  rw [Finset.length_toList] at l
  exact ⟨G,g,by change G.length≤C.length+W.card*V+3;omega,k⟩

end
end CoastlineQ.Own.Box
#print axioms CoastlineQ.Own.Box.closed_of_fit
#print axioms CoastlineQ.Own.Box.single
#print axioms CoastlineQ.Own.Box.many

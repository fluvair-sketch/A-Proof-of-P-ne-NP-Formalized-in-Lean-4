import OriginDomain

/-! A deletion proof is a set of raw, distinct, admissible false facts. Each active proof row leading into the set has to lose a premise. There is a canonical such proof supported entirely on the ancestral cone of the specified false roots. Its existence does not grant its price. -/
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

variable {T : Set Bits} {y : Bits} {D : Finset Bits}
theorem grow (c : A⊆B) (v : link P A z y) : link P B z y := by
  obtain ⟨r,t,m,a,u,f,p,d,l,w,q,e,h⟩ := v
  exact ⟨r,t,m,a,u,f,p,d,l,change_prior w (fun _ _ j => c j),q,e,h⟩
inductive Cone (P : Packet) (A T : Set Bits) : Bits → Prop
  | target {z : Bits} (root : z∈T) (active : Origin.active P z)
      (ok : z∈A) (no : z∉minimum P) : Cone P A T z
  | parent {z y : Bits} (tip : Cone P A T z) (edge : link P A z y)
      (ok : y∈A) (no : y∉minimum P) : Cone P A T y

theorem belongs (p : Cone P A T z) : active P z ∧ z∈A ∧ z∉minimum P := by
  cases p with
  | target _ v u t => exact ⟨v,u,t⟩
  | parent _ e g k => exact ⟨fitted e,g,k⟩
def cone (P : Packet) (A T : Set Bits) := (words (width P.w)).filter (Cone P A T)
theorem member : z∈cone P A T ↔ Cone P A T z := by
  rw [cone,Finset.mem_filter]
  exact and_iff_right_of_imp fun h => (words_iff _ _).mpr (sized (belongs h).1)

def cuts (P : Packet) (A T : Set Bits) (D : Finset Bits) :=
  (∀ z∈D, Cone P A T z) ∧ stable P (remove A D) ∧ ∀ z∈T, z∈A → z∈D

theorem rejects (k : stable P A) :
    stable P (remove A (cone P A T)) := by
  intro y h
  have r : remove A (cone P A T) ⊆ A := fun _ t => t.1
  refine ⟨k (mono P r h),fun v => ?_⟩
  have q := member.mp v
  obtain ⟨z,u,b,e⟩ := predecessor h (belongs q).2.2
  exact u.2 (member.mpr (.parent q (grow r e) u.1 b))

theorem canonical (k : stable P A) (t : ∀ z∈T, active P z ∧ z∉minimum P) :
    cuts P A T (cone P A T) :=
  ⟨fun _ h => member.mp h,rejects k,fun _ h l =>
    member.mpr (.target h (t _ h).1 l (t _ h).2)⟩
theorem minimal (k : stable P A) (t : ∀ z∈T, active P z ∧ z∉minimum P) :
    ∃ D : Finset Bits, cuts P A T D ∧ ∀ E, cuts P A T E → D.card≤E.card := by
  have p : ∃ n : ℕ, ∃ D, cuts P A T D ∧ D.card=n :=
    ⟨_,_,canonical k t,rfl⟩
  obtain ⟨D,a,u⟩ := Nat.find_spec p
  exact ⟨D,a,fun E g => u.trans_le (Nat.find_min' p ⟨E,g,rfl⟩)⟩

theorem physical (l : cuts P A T D) (c : Stop.Codec P)
    (g : Negative P.D P.w P.d P.cfg) (p : z∈D) :
    active P z ∧ z∈A ∧ ¬real P z := by
  obtain ⟨a,b,t⟩ := belongs (l.1 _ p)
  exact ⟨a,b,fun k => t (genuine c g k)⟩

theorem print {C : RawCircuit} (ok : candidate P C) (l : cuts P (allowed C) T D) :
    ∃ G : RawCircuit, candidate P G ∧ G.encode.length≤deletionCost P C D.card ∧
      ∀ z∈T, z.length=width P.w → Binary.observe G z=false := by
  obtain ⟨G,w,p,e⟩ := compile ok.1 (D:=D)
    (fun _ t => sized (belongs (l.1 _ t)).1) l.2.1
  refine ⟨G,w,p,fun x v k => Bool.eq_false_iff.mpr fun u => ?_⟩
  have b := (e x k).mp u
  exact b.2 (l.2.2 x v b.1)

theorem grounded_size (h : cuts P A T D) (p : z∈D) : degree P z<P.d := by
  obtain ⟨t,m,a,w,f,l,_,_,rfl⟩ := (belongs (h.1 _ p)).1
  rw [time P f.1]
  exact l

end
end CoastlineQ.Own.Origin

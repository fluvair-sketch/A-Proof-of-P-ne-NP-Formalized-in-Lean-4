import OriginCone

/-! If a root has no support to level h, block it by deleting only unsupported ancestors from actual supporting rows. Each deleted word lies strictly fewer than h steps back. All leaves are genuine failures of the indicated one-step rule. -/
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

variable {T : Set Bits} {y : Bits}
theorem parent (p : z∈H P A) (h : z∉H P B) :
    ∃ y, y∈A ∧ y∉B ∧ link P A z y := by
  change Forced P A z at p
  cases p with
  | seed r a u d f => exact (h (Forced.seed r a u d f)).elim
  | step r t m a b u d l w =>
    by_contra! none
    apply h
    refine Forced.step r t m a b u d l (change_prior w ?_)
    intro f s y e
    exact Classical.byContradiction fun v =>
      none y e v ⟨r,t,m,a,b,f,u,d,l,w,s,rfl,rfl⟩

inductive Below (P : Packet) (A T : Set Bits) (h : ℕ) : ℕ → Bits → Prop
  | root {z : Bits} (tip : z∈T) (live : active P z)
      (on : z∈A) (short : z∉layer P A h) : Below P A T h h z
  | old {z y : Bits} {k : ℕ} (up : Below P A T h (k+1) z) (edge : link P A z y)
      (on : y∈A) (short : y∉layer P A k) : Below P A T h k y

theorem boundary (s : stable P A) (v : Below P A T h k z) :
    Cone P A T z ∧ z∉layer P A k ∧ 0<k ∧ k≤h := by
  induction v with
  | root t l p b =>
    refine ⟨.target t l p (fun g => b (g _ (valid s h))),b,?_,le_rfl⟩
    cases h
    · exact (b p).elim
    omega
  | @old z y k u e a b ih =>
    refine ⟨.parent ih.1 e a (fun g => b (g _ (valid s k))),b,?_,by omega⟩
    cases k
    · exact (b a).elim
    omega
def guard (P : Packet) (A T : Set Bits) (h : ℕ) :=
  (words (width P.w)).filter (fun z => ∃ k, Below P A T h k z)
theorem entry (s : stable P A) : z∈guard P A T h ↔ ∃ k, Below P A T h k z := by
  rw [guard,Finset.mem_filter]
  exact and_iff_right_of_imp fun ⟨_,v⟩ =>
    (words_iff _ _).mpr (sized (belongs (boundary s v).1).1)
theorem small_cut (s : stable P A)
    (start : ∀ z∈T, active P z) (short : ∀ z∈T, z∈A → z∉layer P A h) :
    cuts P A T (guard P A T h) := by
  have sub : remove A (guard P A T h)⊆A := fun _ v => v.1
  refine ⟨fun z p => ?_,?_,fun z p a => (entry s).mpr ⟨h,.root p (start z p) a (short z p a)⟩⟩
  · obtain ⟨_,v⟩ := (entry s).mp p;exact (boundary s v).1
  intro z w
  refine ⟨s (mono P sub w),fun e => ?_⟩
  obtain ⟨k,v⟩ := (entry s).mp e
  obtain ⟨_,n,p,_⟩ := boundary s v
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨y,g,u,l⟩ := parent (B:=layer P A k) w n
    exact g.2 ((entry s).mpr ⟨k,.old v (grow sub l) g.1 u⟩)

theorem clock (d : bounded P) (r : Below P A T h k z) :
    ∃ x∈T, degree P z+h=degree P x+k := by
  induction r with
  | root t _ _ _ => exact ⟨_,t,rfl⟩
  | old u g _ _ ih =>
    obtain ⟨x,p,e⟩ := ih
    have := one_earlier d g
    exact ⟨x,p,by omega⟩
theorem window (d : bounded P) (s : stable P A) (v : z∈guard P A T h) :
    ∃ x∈T, degree P z≤degree P x ∧ degree P x<degree P z+h := by
  obtain ⟨k,r⟩ := (entry s).mp v
  obtain ⟨_,_,l,b⟩ := boundary s r
  obtain ⟨x,p,e⟩ := clock d r
  exact ⟨x,p,by omega,by omega⟩

end
end CoastlineQ.Own.Origin

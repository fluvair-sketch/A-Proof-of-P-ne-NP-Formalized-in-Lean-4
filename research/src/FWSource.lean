import FWCut

/-! Same-packet, same-header conjunction. Four named slots include
both old reads. Repeated addresses are not asserted to be independent.
The local source relation is extra evidence, NOT a free oracle. -/
namespace CoastlineQ.Own.WeaveCut
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced allowed view)
open _root_.CoastlineQ.Own.Origin (stable H back out oldAddr remove)
open scoped Classical
noncomputable section

abbrev Field := Fin 2 ⊕ Bool

/-- A conservative majority, choosing the first when all three differ. -/
def vote (a b c : Γ) := if b=c then b else a
def mix (a b c : Old) : Old := fun i => vote (a i) (b i) (c i)
def sealedGroup (Y : Set Old) :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, mix a b c ∈ Y
def pairwise (Y : Set Old) (v : Old) :=
  ∀ i j : Field, ∃ w ∈ Y, w i=v i ∧ w j=v j

variable {Y : Set Old} {v : Old}
theorem triple (cls : sealedGroup Y) (h : pairwise Y v) (i j k : Field) :
    ∃ w ∈ Y, w i=v i ∧ w j=v j ∧ w k=v k := by
  obtain ⟨a,ha,ai,aj⟩ := h i j
  obtain ⟨b,hb,bi,bk⟩ := h i k
  obtain ⟨c,hc,cj,ck⟩ := h j k
  refine ⟨mix a b c,cls a ha b hb c hc,?_,?_,?_⟩
  · simp [mix,vote,ai,bi]
  · simp [mix,vote,aj,cj]
  · simp [mix,vote,bk,ck]

/-- With one group for all pairs, two-local support suffices under
closure. This is the four-coordinate majority interpolation argument. -/
theorem assemble (cls : sealedGroup Y) (h : pairwise Y v) : v ∈ Y := by
  obtain ⟨a,ha,a0,a1,a2⟩ := triple cls h (.inl 0) (.inl 1) (.inr false)
  obtain ⟨b,hb,b0,b1,b3⟩ := triple cls h (.inl 0) (.inl 1) (.inr true)
  obtain ⟨c,hc,c0,c2,c3⟩ := triple cls h (.inl 0) (.inr false) (.inr true)
  have eq : mix a b c=v := by
    funext i
    cases i with
    | inl j =>
      fin_cases j
      · simp [mix,vote,a0,b0,c0]
      · simp [mix,vote,a1,b1]
    | inr j =>
      cases j
      · simp [mix,vote,a2,c2]
      · simp [mix,vote,b3,c3]
  exact eq ▸ cls a ha b hb c hc

theorem common_tag {ι : Type} (rows : ι → Set Old) (cls : ∀ i, sealedGroup (rows i)) :
    (∃ i, pairwise (rows i) v) ↔ ∃ i, v ∈ rows i := by
  constructor
  · rintro ⟨i,q⟩
    exact ⟨i,assemble (cls i) q⟩
  · rintro ⟨i,q⟩
    exact ⟨i,fun _ _ => ⟨v,q,rfl,rfl⟩⟩

/-- Two anchors shared across all reports suffice, for any alphabet.
In fact it suffices to use the one joint report on the two read heads. -/
theorem anchored (tag : ∀ w∈Y, ∀ i : Fin 2, w (.inl i)=v (.inl i))
    (h : pairwise Y v) : v ∈ Y := by
  obtain ⟨w,hw,f,g⟩ := h (.inr false) (.inr true)
  have e : w=v := by
    funext i
    cases i with
    | inl j => exact tag w hw j
    | inr j => cases j <;> assumption
  exact e ▸ hw

/-- No mixture of only two distinct source tuples can fake a new tuple. -/
theorem two_sources (a b : Old) (few : ∀ w ∈ Y, w=a ∨ w=b)
    (h : pairwise Y v) : v ∈ Y := by
  by_contra miss
  have gap (u : Old) : ∃ i : Field, u∈Y → u i ≠ v i := by
    by_contra! all
    have one : u∈Y := (all (.inl 0)).1
    have eq : u=v := funext fun i => (all i).2
    exact miss (eq ▸ one)
  obtain ⟨i,hi⟩ := gap a
  obtain ⟨j,hj⟩ := gap b
  obtain ⟨w,p,wi,wj⟩ := h i j
  rcases few w p with rfl|rfl
  · exact hi p wi
  · exact hj p wj

/-- If a bad tuple can be assembled pairwise in the same group, some
three distinct donors in that group break majority closure. -/
theorem fork (h : pairwise Y v) (bad : v∉Y) :
    ∃ a∈Y, ∃ b∈Y, ∃ c∈Y, mix a b c ∉ Y ∧ a≠b ∧ a≠c ∧ b≠c := by
  have fail : ¬sealedGroup Y := fun g => bad (assemble g h)
  unfold sealedGroup at fail
  push Not at fail
  obtain ⟨a,ha,b,hb,c,hc,no⟩ := fail
  refine ⟨a,ha,b,hb,c,hc,no,?_,?_,?_⟩
  · rintro rfl
    exact no ((show mix a a c=a by funext i; simp [mix,vote]).symm ▸ ha)
  · rintro rfl
    exact no ((show mix a b a=a by funext i; simp [mix,vote]).symm ▸ ha)
  · rintro rfl
    exact no ((show mix a b b=b by funext i; simp [mix,vote]).symm ▸ hb)

end
end CoastlineQ.Own.WeaveCut
#print axioms CoastlineQ.Own.WeaveCut.assemble
#print axioms CoastlineQ.Own.WeaveCut.common_tag
#print axioms CoastlineQ.Own.WeaveCut.anchored
#print axioms CoastlineQ.Own.WeaveCut.two_sources
#print axioms CoastlineQ.Own.WeaveCut.fork

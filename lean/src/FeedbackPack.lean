import FeedbackSupport
import FeedbackMatrix

/-! Every canonical negative circuit has a small footprint. All its inputs and failures can be passed together after a change of code. The two selectors are fixed throughout; the packet and the charged bit limit never change. Successive failure sets are disjoint. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

variable {T Z : Finset W} {k : ℕ}
def Kind (p : W) (A R : W → W) (T Z : Finset W) :=
  ∃ S : List W, reserve p S ∧
    ∃ b : Ring (Shore.width p) (offer A p S) (defend R p),
      b.rows⊆T ∧ Z=b.failures
def Packed (p : W) (A R : W → W) (T : Finset W) (F : List (Finset W)) :=
  T.card≤4*Shore.width p*F.length ∧
  (∀ x∈T, x.length=Shore.width p) ∧ F.Pairwise Disjoint ∧
  ∀ Z∈F, Z.Nonempty ∧ Z⊆T ∧ Kind p A R T Z

theorem fresh (e : eligible p) (h : chooses A) (c : Crossing.contest R)
    (q : reserve p S) :
    ∃ b : Ring (Shore.width p) (offer A p S) (defend R p),
      b.failures.Nonempty ∧ Disjoint b.failures S.toFinset ∧
      (∀ x∈b.rows, x.length=Shore.width p) ∧ b.rows.card≤4*Shore.width p := by
  have f := reacts e h c q
  obtain ⟨b⟩ := ring f
  exact ⟨b,b.used.image _,b.avoids f,b.proper f,b.bound.2.2⟩

theorem many (e : eligible p) (h : chooses A) (c : Crossing.contest R)
    (l : 4*Shore.width p*k ≤ Coast.Native.limit p.length) :
    ∃ (T : Finset W) (F : List (Finset W)), F.length=k ∧ Packed p A R T F := by
  induction k with
  | zero => exact ⟨∅,[],rfl,by simp [Packed]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at l
    obtain ⟨T,F,w,b,t,d,a⟩ := ih (by omega)
    rw [w] at b
    have wide : 0<Shore.width p := by
      rw [Crossing.dim e.1]
      unfold Coast.Native.trialBitLength
      omega
    have q : reserve p T.toList := by
      refine ⟨fun r u => t _ (Finset.mem_toList.mp u),?_⟩
      rw [Finset.length_toList]
      omega
    obtain ⟨g,v,x,r,m⟩ := fresh e h c q
    rw [Finset.toList_toFinset] at x
    refine ⟨T∪g.rows,g.failures::F,by rw [List.length_cons,w],?_,?_,?_,?_⟩
    · rw [List.length_cons,w,Nat.mul_succ]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add b m)
    · intro i u
      exact (Finset.mem_union.mp u).elim (t i) (r i)
    · exact List.pairwise_cons.mpr ⟨fun z y => x.mono_right (a _ y).2.1,d⟩
    intro Z y
    rcases List.mem_cons.mp y with rfl|u
    · have sub : g.rows⊆T∪g.rows := Finset.subset_union_right
      have inclusion : g.failures⊆g.rows := Finset.subset_union_right
      exact ⟨v,inclusion.trans sub,T.toList,q,g,sub,rfl⟩
    obtain ⟨ne,l,S,res,b,sub,eq⟩ := a _ u
    have p : T⊆T∪g.rows := Finset.subset_union_left
    exact ⟨ne,l.trans p,S,res,b,sub.trans p,eq⟩

theorem simultaneously (e : eligible p) (h : chooses A) (c : Crossing.contest R)
    (l : 4*Shore.width p*k ≤ Coast.Native.limit p.length) :
    ∃ (T : Finset W) (F : List (Finset W)), F.length=k ∧ Packed p A R T F ∧
      let y := print A p T.toList
      y.length≤p.length^3 ∧ (∀ r∈T, demand p y r) ∧
      ¬demand p y (defend R p y) ∧ defend R p y∉T := by
  obtain ⟨T,F,m,r⟩ := many e h c l
  have u : widthOK p T.toList := fun x s => r.2.1 x (Finset.mem_toList.mp s)
  have n : T.toList.length≤Coast.Native.limit p.length := by
    rw [Finset.length_toList]
    exact r.1.trans (by rw [m];exact l)
  obtain ⟨g,_,b,k⟩ := away e h c u n
  exact ⟨T,F,m,r,g.1,fun _ t => g.2 _ (Finset.mem_toList.mpr t),b,fun t =>
    k (Finset.mem_toList.mpr t)⟩

theorem room (h : p∈Shore.dom) (v : 1024≤p.length) (k : ℕ) (l : 840*k≤Nat.sqrt p.length) :
    4*Shore.width p*k≤Coast.Native.limit p.length := by
  have b : Shore.width p≤15*p.length := by
    rw [Crossing.dim h];unfold Coast.Native.trialBitLength;omega
  unfold Coast.Native.limit
  apply (Nat.le_div_iff_mul_le (by decide : 0<14)).mpr
  have y := Nat.mul_le_mul_right k b
  have d := Nat.mul_le_mul_left p.length l
  nlinarith

end Native

end
end KnotRoundTrip.Next.Feedback

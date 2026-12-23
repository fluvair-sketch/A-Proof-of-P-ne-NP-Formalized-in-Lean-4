import CubeByteSpin

/-! Exact logical cost of not looking at the challenge at all.
A real positive family exhibits the same one-bit exchange and two
nonunit projected blocks, while another short code passes everywhere. -/
namespace KnotRoundTrip.Next.Saturation.Byte
open Complexity Complexity.TM Complexity.CircuitCode CoastlineQ.Own
open Feedback.Native FinalWeave.Cube Drop
open scoped Classical
noncomputable section
variable {j pad : ℕ} {M : TM j} {q : Polynomial ℕ} {T : Finset W} {R : W → W}
def serves (p : W) (A : W → W) :=
  ∀ r : W, r.length=Shore.width p → (A r).length≤p.length^3 ∧ demand p (A r) r

theorem one_bit (M : TM j) (pad : ℕ) (l : 2≤(Shore.page M pad).length) :
    serves (Shore.page M pad) route ∧
      ∀ r : W, Bare.original M pad (tiny (!(side r))) := by
  have bound (b) : (tiny b).encode.length≤(Shore.page M pad).length^3 := by
    rw [size]
    exact (show 7≤2^3 by decide).trans (Nat.pow_le_pow_left l _)
  exact ⟨fun r _ => ⟨bound _,serve M pad r⟩,fun r => ⟨(formed _ _).1,bound _⟩⟩

theorem zero (M : TM j) (pad : ℕ) :
    (∃ c, serves (Shore.page M pad) (fun _ => c)) ↔ Shore.page M pad∈Shore.Q := by
  have dom : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  rw [Shore.original]
  constructor
  · rintro ⟨c,law⟩
    exact ⟨dom,c,(law _ (Head.size (Head.actual M pad))).1,fun _ h => (law _ h).2⟩
  rintro ⟨_,c,l,yes⟩
  exact ⟨c,fun _ h => ⟨l,yes _ h⟩⟩

theorem both_sides (g : Core (Shore.page M pad) T) (l : 2≤(Shore.page M pad).length) :
    ∀ b : Bool, ∃ y∈T, side y=b ∧ ¬demand (Shore.page M pad) (tiny b).encode y := by
  intro b
  have bound : (tiny b).encode.length≤(Shore.page M pad).length^3 :=
    (size b).trans_le ((show 7≤2^3 by decide).trans (Nat.pow_le_pow_left l _))
  by_contra! all
  apply g.whole
  refine ⟨_,bound,fun r h => ?_⟩
  by_cases e : side r=b
  · exact all r (Finset.mem_toList.mp h) e
  have other : (!side r)=b := (by decide : ∀ s t : Bool, s≠t → (!s)=t) _ _ e
  have yes := serve M pad r
  rw [route,other] at yes
  exact yes

def motion (R : W → W) (p r : W) := defend R p (route r)

theorem motion_law (a : Crossing.contest R) (M : TM j) (pad : ℕ) (r : W) :
    let p := Shore.page M pad
    side (motion R p r)= !(side r) ∧ route (motion R p r)=(tiny (side r)).encode ∧
      motion R p (motion R p (motion R p r))=motion R p r := by
  let p := Shore.page M pad
  have flip (v) : side (motion R p v)= !(side v) := (spin a M pad (!(side v))).2.2.1
  have twice (v) : route (motion R p v)=(tiny (side v)).encode := by
    rw [route,flip,Bool.not_not]
  refine ⟨flip r,twice r,?_⟩
  change motion R p (motion R p (motion R p r))=motion R p r
  rw [motion,twice,flip];rfl

def positive (q : Polynomial ℕ) (p : W) :=
    p∈Shore.Q ∧ (∃ c, serves p (fun _ => c) ∧ output (folded q p c)=1) ∧
    serves p route ∧ (∀ b, output (folded q p (tiny b).encode)=0xd93) ∧
    ∀ R, Crossing.contest R → ∀ r, side (motion R p r)= !(side r)

theorem control (h : Contract q) :
    ∃ J, 0<J ∧ ∀ n : ℕ, 0<n →
      (Cylinder.block Bare.loop (J*2^n)).card * 2^Cylinder.overhead Bare.loop=2^(J*2^n) ∧
        ∀ p∈Cylinder.block Bare.loop (J*2^n), positive q p := by
  obtain ⟨J,pos,all⟩ := Bare.pages
  refine ⟨J,pos,fun n k => ⟨(all n).1,fun p v => ?_⟩⟩
  obtain ⟨len,yes,d,b,w,g⟩ := (all n).2 p v
  have eq := w.trans g.page
  have more : 2≤p.length := by
    rw [len]
    exact (Nat.one_lt_two_pow (Nat.ne_of_gt k)).trans_le (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨dom,u,l,good⟩ := (Shore.original p).mp yes
  refine ⟨yes,⟨u,fun _ t => ⟨l,good _ t⟩,(ordinary h _ _).mpr ⟨dom,good⟩⟩,?_,?_,?_⟩
  · rw [eq] at more ⊢
    exact (one_bit _ _ more).1
  · rw [eq]
    exact same_word h _ _
  rw [eq]
  exact fun _ a r => (motion_law a _ _ r).1

end
end KnotRoundTrip.Next.Saturation.Byte

import VObserve
import CTop

/-! A lower bound on the actual sum of both comparisons, for every
input separately. The tests may depend on the entire formula. For an
adaptive decoder, take only the tests on the path at the true hole.
No effective access to the hole is granted to the decoder. -/
namespace KnotRoundTrip.Next.Cube
open BarrierRoundTrip
open Thread (Built ports allowed marks)
open Plain (sound price discarded)
open Shores (span hole)
open scoped Classical
noncomputable section
variable {x y h : W} {d : W → Bool}

theorem marked_count (b : Built x y) (g : sound x y d) :
    2*(marks x d).card=price x y d+1 := by
  obtain ⟨u,p,_⟩ := Thread.unique b
  have exactSet : marks x d=insert u (discarded x y d) := by
    ext a
    rw [marks,discarded,Finset.mem_insert,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨l,v⟩
      by_cases z : Stars.live y a
      · exact .inr ⟨l,v,z⟩
      exact .inl ((Thread.singleton b p _).mp ⟨(b.2.1 _).mpr (allowed.mp l),z⟩)
    · rintro (rfl|⟨l,v,_⟩)
      · exact ⟨allowed.mpr ((b.2.1 _).mp p.1),Plain.says_no b p d g⟩
      exact ⟨l,v⟩
  have miss : u∉discarded x y d := fun a => p.2 (Finset.mem_filter.mp a).2.2
  rw [exactSet,Finset.card_insert_of_notMem miss,Plain.amount b]
  omega

variable {K I : Type} [Field K] [Fintype I]

theorem branch (b : Built x y) (g : sound x y d) (p : hole y h)
    (f : I → Reading K) (k : I → ℕ) (A : I → Finset K)
    (bound : ∀ i, Low (span x) (k i) (f i)) (mem : ∀ i w, w∈ports x → f i w∈A i)
    (same : ∀ w∈ports x, (∀ i, f i w=f i h) → d w=d h) :
    2^(span x-total k A+1)≤price x y d+1 := by
  have s := (b.2.1 _).mp p.1
  obtain ⟨q,l,non,read⟩ := isolate f k A bound (fun i w hw => mem _ _ (allowed.mpr hw)) h s
  have enough := lower l s non
  have sub : support (span x) q ⊆ marks x d := by
    intro a m
    obtain ⟨hm,positive⟩ := member.mp m
    have good := allowed.mpr hm
    exact Finset.mem_filter.mpr ⟨good,(same _ good ((read _ hm).mp positive)).trans
      (Plain.says_no b p _ g)⟩
  rw [← marked_count b g,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0<2)]
  exact enough.trans (Finset.card_le_card sub)

def uses (x : W) (d : W → Bool) (f : I → Reading K) :=
  ∀ a∈ports x, ∀ u∈ports x, (∀ i, f i a=f i u) → d a=d u

theorem every (b : Built x y) (g : sound x y d)
    (f : I → Reading K) (k : I → ℕ) (A : I → Finset K)
    (bound : ∀ i, Low (span x) (k i) (f i)) (mem : ∀ i w, w∈ports x → f i w∈A i)
    (compat : uses x d f) :
    2^(span x-total k A+1)≤price x y d+1 ∧
    2*(2^(span x-total k A)-1:ℤ)≤Top.loop x y d ∧
    (price x y d=1 → span x≤total k A) := by
  obtain ⟨u,p,_⟩ := Thread.unique b
  have le := branch b g p f k A bound mem
    (fun w hw => compat _ hw _ (allowed.mpr ((b.2.1 _).mp p.1)))
  refine ⟨le,?_,?_⟩
  · rw [pow_succ,Plain.amount b] at le
    rw [(Top.pair b g).2.1]
    have z : (2:ℤ)^(span x-total k A)≤((discarded x y d).card:ℤ)+1 := by
      exact_mod_cast (show (2:ℕ)^(span x-total k A)≤(discarded x y d).card+1 by omega)
    omega
  · intro e
    have lo : span x-total k A+1 < 2^(span x-total k A+1) := Nat.lt_two_pow_self
    omega

/-- Direct test on the decoder itself, with a single 0/1 observable. -/
def indicator (K : Type) [Field K] (p : W → Bool) : Reading K := fun a => if p a then 1 else 0

theorem direct (K : Type) [Field K] (b : Built x y) (g : sound x y d) {k : ℕ}
    (order : Low (span x) k (indicator K d)) : 2^(span x-k+1)≤price x y d+1 := by
  obtain ⟨u,p,_⟩ := Thread.unique b
  have nz : indicator K d u≠0 := by simp [indicator,Plain.says_no b p d g]
  have big := lower order ((b.2.1 _).mp p.1) nz
  have set : support (span x) (indicator K d)=marks x d := by
    ext a
    simp [member,marks,allowed,indicator]
  rw [set] at big
  rw [pow_succ',← marked_count b g]
  exact Nat.mul_le_mul_left 2 big

theorem minimum_order (K : Type) [Field K] (b : Built x y) (g : sound x y d)
    (tight : price x y d=1) (k : ℕ) :
    Low (span x) k (indicator K d) ↔ span x≤k := by
  constructor
  · intro h
    have a := direct K b g h
    have low : span x-k+1<2^(span x-k+1) := Nat.lt_two_pow_self
    omega
  exact fun h => increase (all _ _) (by omega)
end
end KnotRoundTrip.Next.Cube

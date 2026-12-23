import VOrder
import Complexitylib.Classes.P.FinsetDomain

/-! Sharp minimum support over every field. The only nontrivial
estimate is recursive: a nonzero difference cannot have more support
than the two disjoint halves together. -/
namespace KnotRoundTrip.Next.Cube
open Complexity
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n : ℕ} {d : ℤ} {f : Reading K}

def support (n : ℕ) (f : Reading K) := keySet n fun w => w.length=n ∧ f w≠0

theorem member {a : W} : a∈support n f ↔ a.length=n ∧ f a≠0 := by
  rw [support,mem_keySet]
  exact ⟨And.right,fun h => ⟨h.1.le,h⟩⟩

theorem count (n : ℕ) (f : Reading K) :
    (support (n+1) f).card=(support n (atBit f false)).card+(support n (atBit f true)).card := by
  let T := fun b => (support n (atBit f b)).image (List.cons b)
  have side (b : Bool) : (T b).card=(support n (atBit f b)).card :=
    Finset.card_image_of_injective _ (fun _ _ eq => (List.cons.inj eq).2)
  have dis : Disjoint (T false) (T true) := by
    rw [Finset.disjoint_left]
    intro a l r
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp l
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp r
    cases e
  have eq : support (n+1) f=T false ∪ T true := by
    ext a
    rcases a with _|⟨(_|_),a⟩ <;>
      simp [member,T,Finset.mem_image,atBit]
  rw [eq,Finset.card_union_of_disjoint dis,side,side]

theorem minimum (bound : Low n d f) (nz : (support n f).Nonempty) :
    2^((n:ℤ)-d).toNat≤(support n f).card := by
  induction n generalizing f d with
  | zero =>
    have size := Finset.card_pos.mpr nz
    obtain ⟨w,h⟩ := nz
    obtain ⟨e,t⟩ := member.mp h
    obtain rfl := List.length_eq_zero_iff.mp e
    rw [Low] at bound
    have k := bound.resolve_right t
    rw [show ((0:ℕ) - d : ℤ).toNat=0 by omega,pow_zero]
    exact size
  | succ n ih =>
    rw [Low] at bound
    rw [count]
    by_cases hit : (support n (delta f)).Nonempty
    · have sub : support n (delta f) ⊆
          support n (atBit f false) ∪ support n (atBit f true) := by
        intro w mem
        obtain ⟨l,z⟩ := member.mp mem
        rw [Finset.mem_union,member,member]
        by_cases y : f (false::w)=0
        · refine Or.inr ⟨l,fun a => z ?_⟩
          change f (true::w)=0 at a
          rw [delta,y,a,sub_zero]
        exact .inl ⟨l,y⟩
      rw [show ((n+1:ℕ):ℤ)-d=(n:ℤ)-(d-1) by omega]
      exact (ih bound.2 hit).trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
    · have same : support n (atBit f false)=support n (atBit f true) := by
        ext w
        rw [member,member]
        by_cases l : w.length=n
        · have eq : f (true::w)=f (false::w) := sub_eq_zero.mp (Classical.byContradiction fun no =>
            hit ⟨w,member.mpr ⟨l,no⟩⟩)
          simp only [atBit,eq]
        simp [l]
      have positive := Finset.card_pos.mpr nz
      rw [count,same] at positive
      have h := ih (bound.1 true) (Finset.card_pos.mp (by omega))
      rw [same,← Nat.mul_two]
      exact (Nat.pow_le_pow_right (by decide : 0<2)
        (show (((n+1:ℕ):ℤ)-d).toNat≤((n:ℤ)-d).toNat+1 by omega)).trans
        (by rw [pow_succ];exact Nat.mul_le_mul_right 2 h)

theorem lower {k : ℕ} (bound : Low n k f) {w : W} (l : w.length=n) (a : f w≠0) :
    2^(n-k)≤(support n f).card := by
  have h := minimum bound ⟨w,member.mpr ⟨l,a⟩⟩
  rwa [show ((n:ℤ)-k).toNat=n-k by omega] at h

end
end KnotRoundTrip.Next.Cube

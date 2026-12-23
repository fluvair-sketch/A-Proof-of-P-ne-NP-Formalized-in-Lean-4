import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
Exact multiplicative complexity of nonzeroness on *any promise*
containing zero, in a straight-line circuit over F₂ with free affine
combination and arbitrary reuse of previous products. This is a
different resource from real CP width and from the dyadic price.
-/
namespace VerifierLift.Parity
noncomputable section
abbrev F := ZMod 2
abbrev Wire (V : Type) := V → F
abbrev Test (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F
variable {V : Type} [AddCommGroup V] [Module F V] {G : List (Wire V)} {f g : Wire V} {m : ℕ}

inductive Free (G : List (Wire V)) : Wire V → Prop where
  | const (c : F) : Free G (fun _ => c)
  | linear (l : Test V) : Free G (fun x => l x)
  | old {f : Wire V} (h : f ∈ G) : Free G f
  | plus {f g : Wire V} (a : Free G f) (b : Free G g) : Free G (fun x => f x + g x)

inductive Built : ℕ → List (Wire V) → Prop where
  | init : Built 0 []
  | gate {k : ℕ} {G : List (Wire V)} {f g : Wire V} (prev : Built k G) (a : Free G f) (b : Free G g) :
      Built (k+1) ((fun x => f x * g x) :: G)

def Computes (m : ℕ) (f : Wire V) := ∃ k ≤ m, ∃ G, Built k G ∧ Free G f

def ZeroOn (S : List (Test V)) (x : V) := ∀ l ∈ S, l x = 0
def Flat (S : List (Test V)) (f : Wire V) :=
  ∃ l : Test V, ∀ x, ZeroOn S x → f x = f 0 + l x

theorem Free.keep (h : Free G f) (u : Wire V) : Free (u :: G) f := by
  induction h with
  | const c => exact .const c
  | linear l => exact .linear l
  | old p => exact .old (List.mem_cons_of_mem _ p)
  | plus _ _ a b => exact .plus a b

theorem Free.flat {S : List (Test V)} (h : Free G f)
    (prev : ∀ u ∈ G, Flat S u) : Flat S f := by
  induction h with
  | const c => exact ⟨0,by simp⟩
  | linear l => exact ⟨l,by simp⟩
  | old p => exact prev _ p
  | plus _ _ a b =>
    obtain ⟨l,u⟩ := a
    obtain ⟨k,v⟩ := b
    refine ⟨l+k,fun x h => ?_⟩
    dsimp only
    rw [u x h,v x h,LinearMap.add_apply]
    ac_rfl

theorem ZeroOn.tail {S : List (Test V)} {a : Test V} {x : V} (h : ZeroOn (a :: S) x) :
    ZeroOn S x := fun l hl => h l (List.mem_cons_of_mem _ hl)

/-- Kill the homogeneous part of one input at each product. Earlier
wires need only remain affine, not constant, on the resulting subspace. -/
theorem Built.restrict (h : Built m G) :
    ∃ S : List (Test V), S.length = m ∧ ∀ u ∈ G, Flat S u := by
  induction h with
  | init => exact ⟨[],rfl,by simp⟩
  | @gate k G f g _ ha hb ih =>
    obtain ⟨S,len,prev⟩ := ih
    obtain ⟨l,a⟩ := ha.flat prev
    obtain ⟨r,b⟩ := hb.flat prev
    refine ⟨l :: S,by simp [len],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|old
    · refine ⟨f 0 • r,fun x h => ?_⟩
      have z := h l (by simp)
      dsimp only
      rw [a x h.tail,b x h.tail,z,add_zero,mul_add,LinearMap.smul_apply,smul_eq_mul]
    · obtain ⟨t,eq⟩ := prev u old
      exact ⟨t,fun x h => eq x h.tail⟩

/-- A product budget gives a linear test set for the zero fibre. -/
theorem fiber (h : Computes m f) :
    ∃ S : List (Test V), S.length ≤ m+1 ∧ ∀ x, ZeroOn S x → f x = f 0 := by
  obtain ⟨k,le,G,b,g⟩ := h
  obtain ⟨S,len,flat⟩ := b.restrict
  obtain ⟨l,a⟩ := g.flat flat
  refine ⟨l :: S,by simp [len,le],fun x h => ?_⟩
  rw [a x h.tail,h l (by simp),add_zero]

def Detects (P : Set V) (S : List (Test V)) := ∀ x ∈ P, ZeroOn S x → x = 0
def Solves (P : Set V) (m : ℕ) :=
  ∃ f : Wire V, Computes m f ∧ f 0 = 0 ∧ ∀ x ∈ P, f x = 0 ↔ x = 0

private theorem bit (a : F) : a = 0 ∨ a = 1 := by
  rw [← ZMod.val_eq_zero a, ← ZMod.val_eq_one (by decide : 1 < 2) a]
  have h := ZMod.val_lt a
  omega

private theorem disjunction (a b : F) : a + b + a*b = 0 ↔ a = 0 ∧ b = 0 := by
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> decide

def any : List (Test V) → Wire V
  | [] => fun _ => 0
  | l :: L => fun x => l x + any L x + l x * any L x

theorem any_zero (S : List (Test V)) (x : V) : any S x = 0 ↔ ZeroOn S x := by
  induction S with
  | nil => simp [any,ZeroOn]
  | cons l L ih => simp only [any,disjunction,ih,ZeroOn,List.forall_mem_cons]

theorem combine (l : Test V) (h : Computes m f) :
    Computes (m+1) (fun x => l x + f x + l x * f x) := by
  obtain ⟨k,le,G,b,a⟩ := h
  refine ⟨k+1,Nat.succ_le_succ le,_,b.gate (.linear l) a,?_⟩
  exact .plus (.plus (.linear l) (a.keep _)) (.old (by simp))

theorem any_cost (S : List (Test V)) : Computes (S.length-1) (any S) := by
  induction S with
  | nil => exact ⟨0,le_rfl,[],.init,.const 0⟩
  | cons l L ih =>
    cases L with
    | nil =>
      have h : any [l] = fun x => l x := by funext x; simp [any]
      rw [h]
      exact ⟨0,le_rfl,[],.init,.linear l⟩
    | cons t ts =>
      have h := combine l ih
      exact h

/-- The least possible AND count is the least number of separating
linear bits minus one, truncated at zero. The promise can be arbitrary. -/
theorem characterization (P : Set V) (m : ℕ) :
    Solves P m ↔ ∃ S : List (Test V), S.length ≤ m+1 ∧ Detects P S := by
  constructor
  · rintro ⟨f,h,z,ok⟩
    obtain ⟨S,len,fiberEq⟩ := fiber h
    exact ⟨S,len,fun x hx zero => (ok x hx).mp ((fiberEq x zero).trans z)⟩
  · rintro ⟨S,len,all⟩
    obtain ⟨k,le,G,b,a⟩ := any_cost S
    refine ⟨any S,⟨k,by omega,G,b,a⟩,(any_zero S _).mpr (by simp [ZeroOn]),?_⟩
    intro x hx
    rw [any_zero]
    exact ⟨all x hx,fun e => by simp [ZeroOn,e]⟩

variable {I : Type} [Fintype I]

theorem independent (S : List (Test (I → F))) (h : Detects Set.univ S) :
    Fintype.card I ≤ S.length := by
  classical
  let read := fun (x : I → F) (j : Fin S.length) => (S.get j) x
  have inj : Function.Injective read := by
    intro x y eq
    apply sub_eq_zero.mp
    apply h _ (Set.mem_univ _)
    intro l mem
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
    subst l
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr (congrFun eq j))
  have card := Fintype.card_le_of_injective read inj
  simp only [Fintype.card_fun,Fintype.card_fin,F,ZMod.card] at card
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card

theorem unrestricted : IsLeast {m | Solves (Set.univ : Set (I → F)) m}
    (Fintype.card I - 1) := by
  classical
  constructor
  · apply (characterization _ _).mpr
    let L := (Finset.univ : Finset I).toList.map (fun i => (LinearMap.proj i : Test (I → F)))
    refine ⟨L,by simp [L];omega,fun x _ h => ?_⟩
    funext i
    exact h (LinearMap.proj i) (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  · intro m a
    obtain ⟨S,len,h⟩ := (characterization _ _).mp a
    have := independent S h
    omega

end
end VerifierLift.Parity

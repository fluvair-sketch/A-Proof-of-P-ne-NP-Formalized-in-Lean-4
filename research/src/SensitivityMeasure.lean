import SensitivityFields
import SensitivityConnect

/-! Distances are of finite honest ticket coordinates only.
Two lower solutions carrying opposite values differ throughout
the data chain and at the first auxiliary of every clause. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

def dataSet (n : ℕ) := (range (2*n+1)).image (X n)
def firstSet (n : ℕ) := (range (6*n)).image (F n)
def lastSet (n : ℕ) := (range (6*n)).image (G n)
def keySet (n : ℕ) := dataSet n ∪ firstSet n
def changes (n : ℕ) (u v : TotalAssignment) :=
  (range (size (page n))).filter fun i => u i≠v i
def hamming (n : ℕ) (u v : TotalAssignment) := (changes n u v).card
def distance (n : ℕ) (x y : Bits) := hamming n (Assignment.get x) (Assignment.get y)
def valid (n : ℕ) (b : Bool) (u : TotalAssignment) :=
  ok (page n) {peak with mode:=b} u

theorem left (h : valid n false a) : ok (page n) peak a := h
theorem lift (h : valid n false a) : valid n true (set (page n) true a) :=
  ⟨Single.lift h.1,at_mode _ _ _,by rw [payload];exact h.2.2⟩
theorem exact (h : target (page n) b w) : valid n b (Assignment.get w) := ⟨word h,h.2⟩
theorem emits (g : valid n b u) : target (page n) b (encode (page n) u) :=
  good g.1 g.2.1 g.2.2

theorem data_card (n : ℕ) : (dataSet n).card=2*n+1 :=
  (card_image_of_injective _ (show Function.Injective (X n) by
    intro i j h;rw [xloc,xloc] at h;omega)).trans (card_range _)
theorem first_card (n : ℕ) : (firstSet n).card=6*n :=
  (card_image_of_injective _ (show Function.Injective (F n) by
    intro i j h;rw [floc,floc] at h;omega)).trans (card_range _)
theorem last_card (n : ℕ) : (lastSet n).card=6*n :=
  (card_image_of_injective _ (show Function.Injective (G n) by
    intro i j h;rw [gloc,gloc] at h;omega)).trans (card_range _)
theorem quantity (e : 0<n) : (keySet n).card=8*n+1 := by
  have h : Disjoint (dataSet n) (firstSet n) := by
    apply Finset.disjoint_left.mpr
    intro i p q
    obtain ⟨x,l,rfl⟩ := mem_image.mp p
    obtain ⟨y,_,k⟩ := mem_image.mp q
    exact (later e (j:=y) (Nat.le_of_lt_succ (mem_range.mp l))).ne k.symm
  rw [keySet,card_union_of_disjoint h,data_card,first_card];omega

theorem forced (e : 0<n) (h : valid n false u) (g : valid n false v)
    (p : value n u≠value n v) : keySet n⊆changes n u v := by
  have x := pinned (left h)
  have y := pinned (left g)
  intro i b
  rcases mem_union.mp b with t|t
  · obtain ⟨j,l,rfl⟩ := mem_image.mp t
    have k := Nat.le_of_lt_succ (mem_range.mp l)
    exact mem_filter.mpr ⟨mem_range.mpr (data_size e k),by rw [x _ k,y _ k];exact p⟩
  obtain ⟨j,l,rfl⟩ := mem_image.mp t
  have k := mem_range.mp l
  refine mem_filter.mpr ⟨mem_range.mpr (early k),?_⟩
  rw [(reason x (left h) j k).1,(reason y (left g) j k).1]
  have z : ∀ a b d : Bool, a≠b → (!(a==d))≠(!(b==d)) := by decide
  exact z _ _ _ p
theorem far (e : 0<n) (h : valid n false u) (g : valid n false v)
    (p : value n u≠value n v) : 8*n+1≤hamming n u v :=
  (quantity e).symm.trans_le (card_le_card (forced e h g p))
theorem near (h : Chambers.near u v) : hamming n u v≤1 := by
  obtain ⟨j,e⟩ := h
  have k : changes n u v⊆{j} := fun i t => mem_singleton.mpr
    (Classical.byContradiction (fun h => (mem_filter.mp t).2 (e _ h)))
  exact (card_le_card k).trans (card_singleton _).le
theorem compare (n : ℕ) (u v : TotalAssignment) :
    distance n (encode (page n) u) (encode (page n) v)=hamming n u v := by
  rw [distance,hamming,hamming]
  apply congrArg Finset.card
  ext i
  simp only [changes,mem_filter,mem_range]
  exact and_congr_right fun k => by rw [encode,encode,Assignment.ofFn_get _ k,Assignment.ofFn_get _ k]

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity

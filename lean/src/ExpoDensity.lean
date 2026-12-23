import ExpoCollision
import Complexitylib.SAT.ThreeSAT.Headline

/-! A fixed fraction of errors for each prescribed finite family
of P tests, even allowing an arbitrary suffix-dependent interpreter.
In contrast, the same all-suffix property fails on the original
unary CNF coding for the elementary reason exhibited at the end. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section
open Complexity.SAT
variable {J : Type} [Fintype J] (d : J → Language)

def finiteView (L : Language) (n : ℕ) :=
  ∀ u : W, ∃ a b : W, a.length=n ∧ b.length=n ∧ a≠b ∧
    a++u∈L ∧ b++u∉L ∧ ∀ j, (a++u∈d j ↔ b++u∈d j)

def widthSet (n : ℕ) :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

theorem size (n : ℕ) : (widthSet n).card=2^n := by
  rw [widthSet,Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ]
  simp
theorem mem {n : ℕ} {w : W} : w∈widthSet n ↔ w.length=n := by
  rw [widthSet,Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩;exact List.length_ofFn
  rintro rfl
  exact ⟨w.get,Finset.mem_univ _,List.ofFn_get _⟩

def wrong (d : J → Language) (L : Language) (m n : ℕ) (B : W → Table J) :=
  (widthSet (m+n)).filter (fun x => ¬(B (x.drop m) (view d x)=true ↔ x∈L))

omit [Fintype J] in
theorem count_wrong {m : ℕ} {L : Language} (h : finiteView d L m)
    (n : ℕ) (B : W → Table J) : 2^n≤(wrong d L m n B).card := by
  have one (u : W) : ∃ x : W, x.length=m+u.length ∧ x.drop m=u ∧
      ¬(B u (view d x)=true ↔ x∈L) := by
    obtain ⟨a,b,q,r,_,p,f,c⟩ := h u
    have eq : view d (a++u)=view d (b++u) := funext fun j => decide_eq_decide.mpr (c j)
    by_cases y : B u (view d (a++u))=true
    · refine ⟨b++u,by simp [r],?_,fun e => f (e.mp (by rwa [←eq]))⟩
      exact (show List.drop m (b++u)=u by rw [←r,List.drop_left])
    exact ⟨a++u,by simp [q],by rw [←q,List.drop_left],fun e => y (e.mpr p)⟩
  choose f a b c using one
  have inj : Function.Injective f := fun u v e =>
    (b u).symm.trans ((congrArg (List.drop m) e).trans (b v))
  have sub : (widthSet n).image f ⊆ wrong d L m n B := by
    intro x h
    obtain ⟨u,l,rfl⟩ := Finset.mem_image.mp h
    have g := mem.mp l
    exact Finset.mem_filter.mpr ⟨mem.mpr ((a u).trans (by rw [g])),by rw [b];exact c _⟩
  have v := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ inj,size] at v

theorem lower_density (p : ∀ j, d j∈P) :
    ∃ m : ℕ, ∀ n : ℕ, ∀ B : W → Table J,
    2^n≤(wrong d hard m n B).card ∧ (widthSet (m+n)).card=2^m*2^n := by
  obtain ⟨m,h⟩ := same_suffix d p
  exact ⟨m,fun n B => ⟨count_wrong d h n B,by rw [size,pow_add]⟩⟩

theorem last (φ : CNF) : φ.encode=[] ∨ ∃ v : W, φ.encode=v++[false] := by
  induction φ with
  | nil => exact .inl rfl
  | cons c φ ih =>
    right
    rw [CNF.encode_cons]
    rcases ih with h|⟨v,h⟩
    · exact ⟨c.encode++[true],by simp [h]⟩
    exact ⟨c.encode++[true,false]++v,by simp only [h,List.append_assoc]⟩

theorem no_code (x : W) : x++[true]∉ThreeSAT.language := by
  intro h
  obtain ⟨w,⟨φ,t,_⟩,_⟩ := (ThreeSAT.mem_language_iff_witness _).mp h
  rcases last φ with v|⟨y,v⟩
  · have r := t.trans v
    simp at r
  have r := congrArg List.reverse (t.trans v)
  simp at r

omit [Fintype J] in
theorem literal_barrier (n : ℕ) : ¬finiteView d ThreeSAT.language n := by
  intro h;obtain ⟨a,_,_,_,_,p,_⟩ := h [true]
  exact no_code a p

end
end KnotRoundTrip.Next.Expo

import SparseOrdinary

/-! A thinning lemma stated entirely as finite dependence.
All suboracles of a single infinite set work simultaneously,
including arbitrary finite changes to them. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT 
open BarrierRoundTrip.OracleCompile (Job Code)
open scoped Classical
noncomputable section

def unbounded (S : Language) := ∀ n : ℕ, ∃ x∈S, n < x.length
def small (S H : Language) := ∃ n, ∀ z∈S, n < z.length → z∈H
def agrees (n : ℕ) (S T : Language) := ∀ z : W, z.length≤n → (z∈S ↔ z∈T)
def window (n : ℕ) := keySet n (fun _ => True)

theorem bounded {S : Language} (h : S.Finite) :
    ∃ n, ∀ z∈S, z.length≤n := by
  exact ⟨h.toFinset.sup List.length,fun z t =>
    Finset.le_sup (f:=List.length) (h.mem_toFinset.mpr t)⟩

theorem infinite_iff (S : Language) : S.Infinite ↔ unbounded S := by
  constructor
  · intro h n
    by_contra! u
    exact h ((window n).finite_toSet.subset (fun z l => mem_keySet.mpr ⟨u z l,True.intro⟩))
  intro p f
  obtain ⟨n,h⟩ := bounded f
  obtain ⟨z,l,r⟩ := p n
  exact r.not_ge (h _ l)

theorem near_sub {S H F : Language} (p : S⊆H∪F) (f : F.Finite) : small S H := by
  obtain ⟨n,h⟩ := bounded f
  exact ⟨n,fun z l r => (p l).resolve_right (fun b => r.not_ge (h z b))⟩

def gaps (H : Language) (g : ℕ → ℕ) :=
  ∀ k, ∃ d≥k, ∀ x∈H, x.length≤d ∨ g d < x.length

theorem thinning {S : Language} (h : S.Infinite) (g : ℕ → ℕ) :
    ∃ H⊆S, H.Infinite ∧ gaps H g := by
  choose f a b using (infinite_iff S).mp h
  let y : ℕ → W := Nat.rec (f 0) (fun _ prev => f (max prev.length (g prev.length)))
  have grow (n : ℕ) : max (y n).length (g (y n).length) < (y (n+1)).length := b _
  have mi : StrictMono (fun n => (y n).length) :=
    strictMono_nat_of_lt_succ (fun n => (le_max_left _ _).trans_lt (grow n))
  have long (n : ℕ) : n≤(y n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (mi (Nat.lt_succ_self _)))
  have sub : Set.range y ⊆ S := by
    rintro _ ⟨n,rfl⟩
    cases n
    · exact a 0
    next n => exact a (max (y n).length (g (y n).length))
  refine ⟨_,sub,(infinite_iff _).mpr (fun n => ⟨y (n+1),⟨n+1,rfl⟩,long (n+1)⟩),fun k => ?_⟩
  refine ⟨_,long k,?_⟩
  rintro _ ⟨n,rfl⟩
  rcases le_or_gt n k with l|l
  · exact .inl (mi.monotone l)
  exact .inr (((le_max_right _ _).trans_lt (grow k)).trans_le (mi.monotone l))

def openAtFinite (P : Language → Prop) :=
  ∀ F : Finset W, ∃ n, ∀ A : Language, agrees n (↑F) A → P A

def frontier (r : ℕ → Finset W → ℕ) (m : ℕ) :=
  (Finset.range (m+1)).sup (fun i => (window m).powerset.sup (fun F => r i F))

theorem restriction (T : Language) (d : ℕ) :
    ∃ F : Finset W, F⊆window d ∧ ∀ x, x∈F ↔ x∈T ∧ x.length≤d := by
  refine ⟨(window d).filter (·∈T),Finset.filter_subset _ _,fun x => ?_⟩
  rw [Finset.mem_filter,window,mem_keySet];tauto

theorem simultaneous (P : ℕ → Language → Prop) (h : ∀ i, openAtFinite (P i))
    {S : Language} (v : S.Infinite) :
    ∃ H⊆S, H.Infinite ∧ ∀ A, small A H → ∀ i, P i A := by
  choose r yes using h
  obtain ⟨H,l,q,k⟩ := thinning v (frontier r)
  refine ⟨H,l,q,?_⟩
  rintro A ⟨m,b⟩ i
  obtain ⟨d,w,p⟩ := k (max m i)
  obtain ⟨F,t,f⟩ := restriction A d
  have bound : r i F≤frontier r d := by
    refine (Finset.le_sup (f:=fun D => r i D) (Finset.mem_powerset.mpr t)).trans ?_
    exact Finset.le_sup (f:=fun j => (window d).powerset.sup (r j))
      (Finset.mem_range.mpr (by omega))
  apply yes i F
  intro x e
  change x∈F ↔ _
  rw [f]
  refine and_iff_left_of_imp ?_
  intro a
  by_contra u
  have z := p x (b x a (by omega))
  exact z.elim u (fun o => o.not_ge (e.trans bound))

end
end KnotRoundTrip.Next.Sparse

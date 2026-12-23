import VLLocalApprox

/-!
At level two the minimum nonzero witness mass is already attained
by a single terminal row on a satisfiable legal formula. Arbitrarily
high fixed levels permit arbitrarily accurate positive slack, uniformly
in the box. Exact feasibility at one fixed level remains undecided.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open Complexity PNP
open LivePairs (Query view yes)
open Inventory (domain member defect)
open Inventory.Genuine (Pattern Tail point addr prefix_length)
variable {k L m : ℕ}

theorem tiny (a : k≤2) (b : 14*m+14≤L) (g : Pattern m) (t : Tail m) :
    Seal k L {point false g t} (point true g t) (addr true t) ∧
    Mark k L 1 := by
  have fits (x : Bool) : point x g t∈domain L := by
    simp only [member,point,Inventory.Genuine.size,prefix_length];exact ⟨b,b⟩
  have h : height (point false g t)=0 := by
    simp only [height,point,Inventory.Genuine.size,prefix_length,Nat.sub_self]
  have no := Inventory.Genuine.false_answer g t
  have use := local_no no
  have match' := LivePairs.lower a (Inventory.Genuine.same g t)
  have ext : Follow.Ext (point true g t) (addr true t) :=
    ⟨Inventory.Genuine.accepts g t,List.prefix_rfl⟩
  have leaf := Tree.leaf (k:=k) _ (fits false) h (use h)
  rw [match'] at leaf
  refine ⟨⟨⟨Finset.singleton_subset_iff.mpr (fits false),?_,?_,?_⟩,fits true,ext,
    _,Finset.mem_singleton_self _,match'⟩,_,fits true,_,ext,leaf⟩
  · intro x hx y hy _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  · intro x hx
    rwa [Finset.mem_singleton.mp hx]
  · intro x hx gt
    rw [Finset.mem_singleton.mp hx,h] at gt
    omega

theorem first (a : k≤2) (b : 14≤L) :
    High k L ∧ IsLeast (losses k L) (1/2) := by
  have h : Mark k L 1 := (tiny (m:=0) a b (fun _ => 0) (fun _ => false)).2
  have min := minimum h (by
    rintro _ ⟨_,_,_,_,t⟩
    exact t.positive)
  exact ⟨(high _ _).mpr h.sound,by norm_num at min;exact min⟩

theorem all_lengths (k : ℕ) :
    ((∀ L, Low k L) ↔ ∃ x, ∀ L, Fits k L x 0) ∧
    ((∃ L, High k L) ↔ ∃ b : ℕ, 1≤b ∧ ∀ x e,
       (∀ L, Fits k L x e) → 1≤(b:ℝ)*e) := by
  have exactAll : (∀ L, Low k L) ↔ ∃ x, ∀ L, Fits k L x 0 := by
    constructor
    · intro all
      let x := fun t => if (∃ u, yes u ∧ view k u=t) then (1:ℝ) else 0
      have exact' (u : Query) : x (view k u)=(if yes u then 1 else 0) := by
        have h : (∃ v, yes v ∧ view k v=view k u) ↔ yes u := by
          constructor
          · rintro ⟨v,z,eq⟩
            let L := u.1.length+u.2.length+v.1.length+v.2.length
            have a : u∈domain L := member.mpr (by unfold L;omega)
            have b : v∈domain L := member.mpr (by unfold L;omega)
            exact (pure ((low k L).mp (all L)) a).mp ⟨v,Inventory.on.mpr ⟨b,z⟩,eq⟩
          · exact fun z => ⟨u,z,rfl⟩
        simp only [x,h]
      refine ⟨x,fun L => ?_⟩
      have z := (low k L).mp (all L)
      have qeq (v : Query) (mem : v∈domain L) :
          x (view k v)=shade k L (view k v) := by
        simp only [exact',shade,pure z mem]
      have orig := upper z
      refine ⟨fun u a w h => by rw [qeq _ a];exact orig.1 _ a _ h,fun u a use => ?_⟩
      have eq : demand k u x=demand k u (shade k L) := by
        rw [demand,demand,qeq _ a]
        split
        · rfl
        · next nz =>
          rw [qeq _ (inside a (Nat.pos_of_ne_zero nz) false),
            qeq _ (inside a (Nat.pos_of_ne_zero nz) true)]
      rw [eq];exact orig.2 _ a use
    · rintro ⟨x,h⟩ L
      exact (corresponding k L).2.1.mpr ⟨x,h L⟩
  refine ⟨exactAll,?_⟩
  · constructor
    · rintro ⟨L,h⟩
      refine ⟨2^capacity k,Nat.one_le_pow _ _ (by decide),fun x e f => ?_⟩
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact (corresponding k L).2.2.2.mp h x e (f L)
    · rintro ⟨b,_,h⟩
      by_contra! none
      have l (L : ℕ) : Low k L := by
        rw [low];exact Nat.eq_zero_of_not_pos (fun a => none L ((high k L).mpr a))
      obtain ⟨x,g⟩ := exactAll.mp l
      have := h x 0 g
      norm_num at this

end
end VerifierLift.Local

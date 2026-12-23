import LiftFinish

/-!
A record is made BEFORE the context (the address of an elevator
triple) is announced. The first and second move may use this address,
the complete record and the first feedback. No computational bound
is needed for the record or for the decision trees.
-/
namespace Elevator.Context
open scoped Classical
noncomputable section
open Fintype
abbrev Layout (m : ℕ) := Fin m → World
variable {m : ℕ} {Y : Type}

def support (f : Layout m → Y) (y : Y) (j : Fin m) : Finset World :=
  Finset.univ.filter fun w => ∃ x, f x=y ∧ x j=w

theorem occurs (f : Layout m → Y) (y : Y) (j : Fin m) (w : World) :
    w∈support f y j ↔ ∃ x, f x=y ∧ x j=w := by simp [support]

theorem worlds : Fintype.card World=6 := by simp [World,Door]
theorem capacity [Fintype Y] (f : Layout m → Y) (d : ℕ)
    (small : ∀ y j, (support f y j).card≤d) :
    6^m ≤ Fintype.card Y * d^m := by
  have fit (y : Y) (j : Fin m) : Nonempty (↥(support f y j) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin];exact small _ _)
  let pos (y : Y) (j : Fin m) := (fit y j).some
  let entries (x : Layout m) (j : Fin m) : ↥(support f (f x) j) :=
    ⟨x j,(occurs f (f x) j (x j)).mpr ⟨_,rfl,rfl⟩⟩
  let encode (x : Layout m) := (f x,fun j => pos (f x) j (entries x j))
  have distinguish (j : Fin m) {a b : Y} {w : ↥(support f a j)} {v : ↥(support f b j)}
      (e : a=b) (h : pos a j w=pos b j v) : w.val=v.val := by
    subst b
    exact congrArg Subtype.val ((pos a j).injective h)
  have inj : Function.Injective encode := by
    intro x z eq
    funext j
    exact distinguish j (w:=entries x j) (v:=entries z j) (congrArg Prod.fst eq)
      (congrFun (congrArg Prod.snd eq) j)
  have count := Fintype.card_le_of_injective encode inj
  simpa [Layout,World,Door,Fintype.card_fun] using count

theorem largest (U : Finset World) (ok : two ↑U) : U.card≤4 := by
  obtain ⟨d,next,h⟩ := ok
  have miss : ∀ a b : Door, ∀ v : Venue, v≠0 →
      ∃ w, room w a=v ∧ a≠w.1 ∧ b≠w.1 := by decide
  obtain ⟨u,hu,e,r⟩ := miss d (next 1) 1 (by decide)
  obtain ⟨v,hv,k,s⟩ := miss d (next 2) 2 (by decide)
  have failU : u∉U := by
    intro m
    have t := (h u m).resolve_left e
    rw [hu] at t
    exact r t
  have failV : v∉U := by
    intro m
    have t := (h v m).resolve_left k
    rw [hv] at t
    exact s t
  have diff : u≠v := fun eq => (by decide : (1:Venue)≠2)
    (hu.symm.trans ((congrArg (fun a => room a d) eq).trans hv))
  have cap := Finset.card_le_univ (insert u (insert v U))
  rw [worlds,Finset.card_insert_of_notMem (by simp [diff,failU]),
    Finset.card_insert_of_notMem failV] at cap
  omega

def online (f : Layout m → Y) :=
  ∃ strategy : Y → Fin m → Rule, ∀ x j, wins (strategy (f x) j) (x j)

theorem online_iff (f : Layout m → Y) : online f ↔
    ∀ y j, two (↑(support f y j)) := by
  constructor
  · rintro ⟨s,h⟩ y j
    refine ⟨(s y j).1,(s y j).2,fun w hw => ?_⟩
    obtain ⟨x,rfl,rfl⟩ := (occurs _ _ _ _).mp hw
    exact h x j
  · intro p
    unfold two at p
    choose a b h using p
    exact ⟨fun y j => (a y j,b y j),fun x j =>
      h (f x) j _ ((occurs _ _ _ _).mpr ⟨x,rfl,rfl⟩)⟩

theorem bits [Fintype Y] {f : Layout m → Y} (p : online f) :
    6^m ≤ Fintype.card Y * 4^m :=
  capacity f 4 fun _ _ => largest _ ((online_iff _).mp p _ _)

theorem missing_arc (f : Layout m → Y) :
    ¬ online f ↔ ∃ y j, containsArc (↑(support f y j)) := by
  rw [online_iff]
  push Not
  exact exists_congr fun _ => exists_congr fun _ => (best _).symm.trans (arc_iff _)

theorem full_column [Fintype Y] (f : Layout m → Y)
    (small : Fintype.card Y * 5^m < 6^m) :
    ∃ j : Fin m, ∃ X : World → Layout m, (∀ w, X w j=w) ∧ ∀ u v, f (X u)=f (X v) := by
  have found : ∃ y j, support f y j=Finset.univ := by
    by_contra! miss
    apply (not_le.mpr small)
    apply capacity f 5
    intro y j
    have e := Finset.card_lt_card (show support f y j ⊂ Finset.univ from
      ⟨Finset.subset_univ _,fun h => miss y j (Finset.Subset.antisymm (Finset.subset_univ _) h)⟩)
    rw [Finset.card_univ,worlds] at e
    omega
  obtain ⟨y,j,e⟩ := found
  have existsAll (w : World) : ∃ x, f x=y ∧ x j=w :=
    (occurs _ _ _ _).mp (e.symm ▸ Finset.mem_univ w)
  choose X seen right using existsAll
  exact ⟨j,X,right,fun u v => (seen u).trans (seen v).symm⟩

theorem large_enough (n m : ℕ) (enough : 5*n≤m) : n*5^m<6^m := by
  have grow (i : ℕ) : (i+5)*5^i ≤ 5*6^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      calc
        (i+1+5)*5^(i+1) = (i+5)*5^i * 6 - i*5^i := by
          apply Nat.eq_sub_of_add_eq;rw [Nat.pow_succ];ring
        _ ≤ (i+5)*5^i*6 := Nat.sub_le _ _
        _ ≤ 5*6^(i+1) := by rw [Nat.pow_succ,← Nat.mul_assoc];exact Nat.mul_le_mul_right _ ih
  have h : 5*(n*5^m)<5*6^m := by
    rw [← Nat.mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) (grow m)
  omega

end
end Elevator.Context
#print axioms Elevator.Context.bits
#print axioms Elevator.Context.missing_arc
#print axioms Elevator.Context.full_column
#print axioms Elevator.Context.large_enough

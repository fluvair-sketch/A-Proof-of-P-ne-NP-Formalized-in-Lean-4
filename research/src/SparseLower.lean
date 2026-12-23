import SparseDefs
import Mathlib.Data.Fintype.Sum

/-!
An adversary for the sparse promise. First answer zero while more than
one outer address can still win. Once only one address remains, defer
the single positive answer in each of its columns to the last fresh
position. The proof charges distinct sites, even if the tree repeats a
query. Both possible leaf completions respect the original support cap.
-/
namespace BarrierRoundTrip.Sparse
open Finset
open scoped Classical
noncomputable section

variable {A C Y : Type}

private def full (a : A) (p : C → Y) : Input A C Y :=
  fun x => decide (x.1 = a ∧ x.2.2 = p x.2.1)

private def omitCol (a : A) (p : C → Y) (c : C) : Input A C Y :=
  fun x => full a p x && decide (x.2.1 ≠ c)

private theorem full_wins (a : A) (p : C → Y) : wins (full a p) :=
  ⟨a,fun c => ⟨p c,decide_eq_true ⟨rfl,rfl⟩⟩⟩

private theorem omit_loses (a : A) (p : C → Y) (c : C) : ¬wins (omitCol a p c) := by
  rintro ⟨b,h⟩
  obtain ⟨y,yes⟩ := h c
  simp [omitCol] at yes

private def possible (S : Finset (Site A C Y)) (a : A) :=
  ∀ c, ∃ y, (a,c,y) ∉ S

private def excluded (S : Finset (Site A C Y)) (a : A) :=
  ∀ b, b ≠ a → ∃ c, ∀ y, (b,c,y) ∈ S

private def late (S : Finset (Site A C Y)) (a : A) (p : C → Y) :=
  ∀ c, (a,c,p c) ∈ S → ∀ y, (a,c,y) ∈ S

private def agree (S : Finset (Site A C Y)) (u t : Input A C Y) :=
  ∀ x ∈ S, u x = t x

/-- If a column is not yet exhausted, postpone its last positive site
by choosing any unseen position. Exhausted columns never change. -/
private theorem postpone {S T : Finset (Site A C Y)} (sub : S ⊆ T)
    {a : A} {p : C → Y} (held : late S a p) :
    ∃ q : C → Y, agree S (full a q) (full a p) ∧ late T a q := by
  have one (c : C) : ∃ z : Y,
      (∀ y, (a,c,y) ∈ S → (y=z ↔ y=p c)) ∧ ((a,c,z) ∈ T → ∀ y, (a,c,y) ∈ T) := by
    by_cases closed : ∀ y, (a,c,y) ∈ T
    · exact ⟨p c,fun _ _ => Iff.rfl,fun _ => closed⟩
    obtain ⟨z,absent⟩ := not_forall.mp closed
    have old : (a,c,p c) ∉ S := fun e => absent (sub (held _ e z))
    refine ⟨z,fun y seen => ?_,fun e => (absent e).elim⟩
    exact iff_of_false (fun e => absent (sub (e ▸ seen))) (fun e => old (e ▸ seen))
  choose q same safe using one
  refine ⟨q,?_,safe⟩
  rintro ⟨b,c,y⟩ seen
  by_cases eq : b=a
  · subst b; simp [full,same c y seen]
  · simp [full,eq]

variable [Fintype A] [Fintype C] [Fintype Y]

private theorem full_small (a : A) (p : C → Y) : small (full a p) := by
  have sub : marks (full a p) ⊆ univ.image (fun c => (a,c,p c)) := by
    rintro ⟨b,c,y⟩ hit
    obtain ⟨e,f⟩ := of_decide_eq_true (mem_filter.mp hit).2
    exact mem_image.mpr ⟨c,mem_univ _,Prod.ext e.symm (Prod.ext rfl f.symm)⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq card_univ)

private theorem omit_small (a : A) (p : C → Y) (c : C) : small (omitCol a p c) := by
  have sub : marks (omitCol a p c) ⊆ marks (full a p) := by
    intro x h
    exact mem_filter.mpr ⟨mem_univ _, (Bool.and_eq_true _ _ |>.mp (mem_filter.mp h).2).1⟩
  exact (card_le_card sub).trans (full_small a p)

private def valid (R : Raw.Tree (Site A C Y)) (S : Finset (Site A C Y)) (t : Input A C Y) :=
  ∀ u, small u → agree S u t → (R.run u = true ↔ wins u)

private theorem follow {x : Site A C Y} {next : Bool → Raw.Tree (Site A C Y)}
    {S : Finset (Site A C Y)} {u t : Input A C Y}
    (ok : valid (.ask x next) S t) (old : agree S u t) :
    valid (next (u x)) (insert x S) u := by
  intro v cap eq
  have r := ok v cap (fun y h => (eq y (mem_insert_of_mem h)).trans (old y h))
  rw [Raw.Tree.run,eq x (mem_insert_self _ _)] at r
  exact r

/-- One whole column at every other address and every column of a. -/
private theorem count {S : Finset (Site A C Y)} {a : A} (others : excluded S a)
    (last : ∀ c y, (a,c,y) ∈ S) : cost A C Y ≤ S.card := by
  let U := univ.erase a
  have ne (b : ↥U) : b.val ≠ a := (mem_erase.mp b.property).1
  choose col covered using fun b : ↥U => others b.val (ne b)
  let place : (↥U ⊕ C) × Y → Site A C Y := fun p =>
    Sum.elim (fun b : ↥U => (b.val,col b,p.2)) (fun c => (a,c,p.2)) p.1
  have inj : Function.Injective place := by
    rintro ⟨b|c,y⟩ ⟨d|e,z⟩ eq
    · have bd : b=d := Subtype.ext (congrArg Prod.fst eq)
      have yz : y=z := congrArg (fun x : Site A C Y => x.2.2) eq
      rw [bd,yz]
    · exact (ne b (congrArg Prod.fst eq)).elim
    · exact (ne d (congrArg Prod.fst eq.symm)).elim
    · have ce : c=e := congrArg (fun x : Site A C Y => x.2.1) eq
      have yz : y=z := congrArg (fun x : Site A C Y => x.2.2) eq
      rw [ce,yz]
  have sub : univ.image place ⊆ S := by
    intro x hx
    obtain ⟨⟨b|c,y⟩,_,rfl⟩ := mem_image.mp hx
    · exact covered b y
    · exact last c y
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_coe,show U.card = Fintype.card A - 1 by
        rw [show U = univ.erase a from rfl,card_erase_of_mem (mem_univ _),card_univ]] at le
  exact le

/-- The last surviving address. Leaving any of its columns unfinished
would allow deleting that column's sole mark without changing the path. -/
private theorem last_address (R : Raw.Tree (Site A C Y)) (S : Finset (Site A C Y))
    (a : A) (p : C → Y) (others : excluded S a) (held : late S a p)
    (ok : valid R S (full a p)) : cost A C Y ≤ S.card + R.depth := by
  induction R generalizing S p with
  | leaf b =>
    have yes := (ok _ (full_small a p) (fun _ _ => rfl)).mpr (full_wins a p)
    apply le_trans _ (Nat.le_add_right _ _)
    apply count others
    intro c
    apply held c
    by_contra absent
    have eq : agree S (omitCol a p c) (full a p) := by
      rintro ⟨u,v,y⟩ mem
      by_cases e : v=c
      · subst v
        have no : ¬(u = a ∧ y=p c) := by
          rintro ⟨rfl,rfl⟩; exact absent mem
        simp [omitCol,full,no]
      · simp [omitCol,e]
    exact omit_loses _ _ c ((ok _ (omit_small a p c) eq).mp yes)
  | ask x next ih =>
    obtain ⟨q,eq,late'⟩ := postpone (subset_insert x S) held
    have rest : excluded (insert x S) a := by
      intro b ne
      obtain ⟨c,h⟩ := others b ne
      exact ⟨c,fun y => mem_insert_of_mem (h y)⟩
    have le := ih (full a q x) _ _ rest late' (follow ok eq)
    have grow := card_insert_le x S
    have child := Raw.Tree.next_le x next (full a q x)
    omega

private theorem zero_path [Nonempty C] (R : Raw.Tree (Site A C Y))
    (S : Finset (Site A C Y)) (live : ∃ a, possible S a)
    (ok : valid R S (fun _ => false)) : cost A C Y ≤ S.card + R.depth := by
  induction R generalizing S with
  | leaf b =>
    obtain ⟨a,h⟩ := live
    choose p fresh using h
    have eq : agree S (full a p) (fun _ => false) := by
      rintro ⟨u,c,y⟩ seen
      apply decide_eq_false
      rintro ⟨e,f⟩
      exact fresh c ((show (u,c,y) = (a,c,p c) from Prod.ext e (Prod.ext rfl f)) ▸ seen)
    have yes := (ok _ (full_small a p) eq).mpr (full_wins a p)
    have cap : small (fun _ : Site A C Y => false) := by simp [small,marks]
    obtain ⟨u,all⟩ := (ok _ cap (fun _ _ => rfl)).mp yes
    obtain ⟨c⟩ := ‹Nonempty C›
    obtain ⟨_,bad⟩ := all c
    contradiction
  | ask x next ih =>
    by_cases alt : ∃ b, b ≠ x.1 ∧ possible S b
    · obtain ⟨b,ne,yes⟩ := alt
      have keep : possible (insert x S) b := by
        intro c
        obtain ⟨y,off⟩ := yes c
        exact ⟨y,fun mem => (mem_insert.mp mem).elim
          (fun e => ne (congrArg Prod.fst e)) off⟩
      have le := ih false _ ⟨b,keep⟩ (follow ok (u:=fun _ => false) (fun _ _ => rfl))
      have grow := card_insert_le x S
      have child := Raw.Tree.next_le x next false
      omega
    · obtain ⟨a,h⟩ := live
      have unique : a=x.1 := by_contra fun ne => alt ⟨a,ne,h⟩
      have others : excluded S a := by
        intro b ne
        have no : ¬possible S b := fun some => alt ⟨b,ne.trans_eq unique,some⟩
        unfold possible at no
        push Not at no
        exact no
      choose p fresh using h
      refine last_address (.ask x next) S a p others
        (fun c seen => (fresh c seen).elim) ?_
      intro t cap same
      apply ok _ cap
      rintro ⟨u,c,y⟩ seen
      rw [same _ seen]
      apply decide_eq_false
      rintro ⟨e,f⟩
      exact fresh c ((show (u,c,y) = (a,c,p c) from Prod.ext e (Prod.ext rfl f)) ▸ seen)

theorem lower [Nonempty A] [Nonempty C] [Nonempty Y]
    (R : Raw.Tree (Site A C Y)) (ok : correct R) : cost A C Y ≤ R.depth := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have live : possible (∅ : Finset (Site A C Y)) a := fun _ => ⟨y,notMem_empty _⟩
  simpa using zero_path R ∅ ⟨a,live⟩ (fun t cap _ => ok t cap)

end
end BarrierRoundTrip.Sparse

#print axioms BarrierRoundTrip.Sparse.lower

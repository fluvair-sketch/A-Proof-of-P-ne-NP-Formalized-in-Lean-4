import MagicGrid

/-! # Fixed versus adaptive reading order

An answer commits the three cells on a line, with its parity satisfied.
A later answer may change only cells not previously committed. This is the
common-record game of the flagged protocol, not a restriction on classical P.
-/
namespace Online
open MagicGrid
open scoped Classical
noncomputable section

def passes (D : Finset Context) (X : Grid) := ∀ c ∈ D, ok X c
def keeps (D : Finset Context) (X Y : Grid) := ∀ c ∈ D, see X c = see Y c

def changeAt (X : Grid) (i j : Idx) : Grid :=
  fun a b => if a=i ∧ b=j then !(X a b) else X a b

private theorem toggled (t : Triple) (j : Idx) :
    parity (fun a => if a=j then !(t a) else t a) = !parity t := by
  have h : ∀ r : Idx, ∀ a b c : Bool,
      (((if 0=r then !a else a) ^^ (if 1=r then !b else b)) ^^ (if 2=r then !c else c)) =
        !((a ^^ b) ^^ c) := by decide
  exact h j (t 0) (t 1) (t 2)

def switch (X : Grid) (c : Context) (j : Idx) : Grid :=
  if c.1 then changeAt X j c.2 else changeAt X c.2 j

theorem flips (X : Grid) (c : Context) (j : Idx) :
    parity (see (switch X c j) c) = !parity (see X c) := by
  rcases c with ⟨a,i⟩
  have eq : see (switch X (a,i) j) (a,i) =
      (fun k => if k=j then !(see X (a,i) k) else see X (a,i) k) := by
    funext k
    cases a <;> simp [switch,see,changeAt]
  rw [eq]
  exact toggled _ _

theorem fresh (D : Finset Context) (b : Bool) (few : D.card ≤ 2) :
    ∃ j : Idx, (b,j) ∉ D := by
  by_contra h
  have hit (j : Idx) : (b,j) ∈ D := Classical.byContradiction fun ne => h ⟨j,ne⟩
  let f : Idx → ↥D := fun j => ⟨(b,j),hit j⟩
  have inj : Function.Injective f := fun _ _ e => congrArg (fun x : ↥D => x.val.2) e
  have big := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_fin] at big
  omega

theorem unchanged (X : Grid) (c d : Context) (j : Idx)
    (ne : d ≠ c) (other : d ≠ (!c.1,j)) : see X d = see (switch X c j) d := by
  rcases c with ⟨a,i⟩
  rcases d with ⟨b,h⟩
  funext u
  cases a <;> cases b <;> simp [switch,see,changeAt] at ne other ⊢ <;> simp_all

/-- A valid pair can always keep its commitments through three requests,
regardless of order. Repeated questions are harmless. -/
theorem answer (D : Finset Context) (X : Grid) (valid : passes D X)
    (few : D.card ≤ 2) (c : Context) :
    ∃ Y : Grid, keeps D X Y ∧ passes (insert c D) Y := by
  by_cases pass : ok X c
  · exact ⟨X,fun _ _ => rfl,fun d hd => (Finset.mem_insert.mp hd).elim
      (fun e => e.symm ▸ pass) (valid d)⟩
  obtain ⟨j,openSlot⟩ := fresh D (!c.1) few
  have old : keeps D X (switch X c j) := by
    intro d hd
    exact unchanged _ _ _ _ (fun e => pass (e ▸ valid d hd)) (fun e => openSlot (e ▸ hd))
  refine ⟨_,old,?_⟩
  intro d hd
  rcases Finset.mem_insert.mp hd with e|prior
  · subst d
    rw [ok,flips]
    exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ pass
  · rw [ok,← old d prior]
    exact valid d prior

/-- On reading the three rows, every cell is committed. At least one
column is wrong; pick it AFTER seeing the rows. -/
theorem fourth (X : Grid) (rows : tests false X) :
    ∃ j : Idx, ∀ Y : Grid, (∀ i, see X (false,i) = see Y (false,i)) → ¬ ok Y (true,j) := by
  have h : ∃ j : Idx, ¬ ok X (true,j) := by
    by_contra all
    exact incompatible rows (fun j => Classical.byContradiction fun ne => all ⟨j,ne⟩)
  obtain ⟨j,bad⟩ := h
  refine ⟨j,?_⟩
  intro Y agree
  have eq : X = Y := funext fun i => agree i
  exact eq ▸ bad
end
end Online

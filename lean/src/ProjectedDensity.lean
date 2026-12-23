import LocalNatural

/-! Count truth tables before existential projection. An odd column on
eight rows needs at least one cell which is false at every witness. -/
namespace ProjectedDensity
open Weave.OddCube LocalNatural
open scoped Classical
noncomputable section

abbrev Witness (n : ℕ) := Fin n → Bool
abbrev Cell (n : ℕ) := Witness n → Bool
abbrev Table (n : ℕ) := Corner → Corner → Cell n
abbrev Extra (n : ℕ) := Corner → Cell n
abbrev Addresses := Corner → Corner

variable {f : Filling} {n : ℕ}

def project (T : Table n) : Block :=
  fun i j => decide (∃ w, T i j w = true)

abbrev Accepted (f : Filling) (n : ℕ) := {T : Table n // total f (project T) = 1}

theorem hole (hf : Odd f) (T : Accepted f n) (j : Corner) :
    ∃ i, ∀ w, T.val i j w = false := by
  have odd := (accept_iff hf _).mp T.property j
  by_contra absent
  have full : (fun i => project T.val i j) = fun _ => true := by
    funext i
    apply decide_eq_true
    by_contra no
    exact absent ⟨i,fun w => Bool.eq_false_of_not_eq_true (fun y => no ⟨w,y⟩)⟩
  rw [full] at odd
  exact Bool.false_ne_true odd

private def address (hf : Odd f) (T : Accepted f n) : Addresses :=
  fun j => (hole hf T j).choose

private theorem blank (hf : Odd f) (T : Accepted f n) (j : Corner) (w : Witness n) :
    T.val (address hf T j) j w = false := (hole hf T j).choose_spec w

/-- Pack eight arbitrary witness tables into the designated blanks.
One row address per column suffices to recover both inputs. -/
private def pack (hf : Odd f) (a : Accepted f n × Extra n) : Table n × Addresses :=
  (fun i j => if i = address hf a.1 j then a.2 j else a.1.val i j, address hf a.1)

private theorem injective (hf : Odd f) : Function.Injective (pack (n:=n) hf) := by
  rintro ⟨A,x⟩ ⟨B,y⟩ eq
  have addr : address hf A = address hf B := congrArg Prod.snd eq
  have same (i j : Corner) :
      (if i = address hf A j then x j else A.val i j) =
      (if i = address hf B j then y j else B.val i j) :=
    congrFun (congrFun (congrArg Prod.fst eq) i) j
  apply Prod.ext
  · change A = B
    apply Subtype.ext
    funext i j w
    by_cases h : i = address hf A j
    · rw [h,blank hf A,addr,blank hf B]
    · have cells := same i j
      rw [← addr,ite_eq_right h,ite_eq_right h] at cells
      exact congrFun cells w
  · change x = y
    funext j
    have cells := same (address hf A j) j
    rw [← addr,ite_eq_left rfl,ite_eq_left rfl] at cells
    exact cells

theorem extra_size (n : ℕ) : Fintype.card (Extra n) = 2 ^ (8 * 2^n) := by
  change Fintype.card (Corner → (Fin n → Bool) → Bool) = _
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,show Fintype.card Corner = 8 by decide, ← Nat.pow_mul,Nat.mul_comm]

theorem table_size (n : ℕ) : Fintype.card (Table n) = 2 ^ (64 * 2^n) := by
  change Fintype.card (Corner → Extra n) = _
  rw [Fintype.card_fun,extra_size,show Fintype.card Corner = 8 by decide, ← Nat.pow_mul,
    Nat.mul_comm _ 8,← Nat.mul_assoc]

theorem density_bound (hf : Odd f) (n : ℕ) :
    Fintype.card (Accepted f n) * 2 ^ (8 * 2^n) ≤ Fintype.card (Table n) * 2^24 := by
  have cost : Fintype.card Addresses = 2^24 := by
    change Fintype.card (Corner → Corner) = _
    rw [Fintype.card_fun,show Fintype.card Corner = 8 by decide]
    rfl
  have bound := Fintype.card_le_of_injective _ (injective (n:=n) hf)
  rw [Fintype.card_prod,Fintype.card_prod,extra_size,cost] at bound
  exact bound

/- The exact count follows by three independent doublings of one cell.
Each odd pair has one even and one odd component, in either order. -/
private abbrev Tagged {X : Type} (p : X → Bool) (b : Bool) := {x : X // p x = b}
private def twice {X : Type} (p : X → Bool) (g : Bool → X) :=
  bitXor (p (g false)) (p (g true))

private def combine {X : Type} (p : X → Bool) :
    Bool × Tagged p false × Tagged p true → Tagged (twice p) true
  | (b,x,y) => ⟨fun i => if i = b then x.val else y.val, by
      cases b <;> simp [twice,x.property,y.property,bitXor]⟩

private theorem bij {X : Type} (p : X → Bool) : Function.Bijective (combine p) := by
  constructor
  · rintro ⟨b,x,y⟩ ⟨c,u,v⟩ eq
    have cells (i : Bool) : (if i=b then x.val else y.val) =
        (if i=c then u.val else v.val) := congrFun (congrArg Subtype.val eq) i
    have h : b=c := by
      by_contra ne
      have e := cells b
      rw [ite_eq_left rfl,ite_eq_right ne] at e
      exact Bool.false_ne_true (x.property.symm.trans ((congrArg p e).trans v.property))
    subst c
    refine Prod.ext rfl ?_
    change (x,y) = (u,v)
    apply Prod.ext
    · exact Subtype.ext (by simpa using cells b)
    · exact Subtype.ext (by simpa using cells (!b))
  · rintro ⟨g,h⟩
    change bitXor (p (g false)) (p (g true)) = true at h
    cases a : p (g false) <;> cases b : p (g true) <;> rw [a,b] at h
    · exact (Bool.false_ne_true h).elim
    · refine ⟨(false,⟨g false,a⟩,⟨g true,b⟩),Subtype.ext ?_⟩
      funext i; cases i <;> rfl
    · refine ⟨(true,⟨g true,b⟩,⟨g false,a⟩),Subtype.ext ?_⟩
      funext i; cases i <;> rfl
    · exact (Bool.false_ne_true h).elim

def doubleCount (size count : ℕ) := 2 * ((size - count) * count)

private theorem twice_count {X : Type} [Fintype X] (p : X → Bool) :
    Fintype.card (Tagged (twice p) true) =
      doubleCount (Fintype.card X) (Fintype.card (Tagged p true)) := by
  have even : Fintype.card (Tagged p false) = Fintype.card X - Fintype.card (Tagged p true) := by
    simpa [Tagged] using Fintype.card_subtype_compl (fun x => p x = true)
  rw [← Fintype.card_congr (Equiv.ofBijective _ (bij p)), Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, even, doubleCount]

private def present (c : Cell n) := decide (∃ w, c w = true)

private theorem cell_size (n : ℕ) : Fintype.card (Cell n) = 2^(2^n) := by
  change Fintype.card ((Fin n → Bool) → Bool) = _
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

private theorem present_count (n : ℕ) :
    Fintype.card (Tagged (present (n:=n)) true) = 2^(2^n) - 1 := by
  have zero : Fintype.card (Tagged (present (n:=n)) false) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨fun _ => false,by simp [present]⟩, ?_⟩
    rintro ⟨c,nothing⟩
    apply Subtype.ext; funext w
    exact Bool.eq_false_of_not_eq_true fun h =>
      Bool.false_ne_true (nothing.symm.trans (decide_eq_true ⟨w,h⟩))
  have eq := Fintype.card_subtype_compl (fun x : Cell n => present x = false)
  rw [cell_size,zero] at eq
  simpa [Tagged] using eq

private def splitColumns (hf : Odd f) :
    Accepted f n ≃ (Corner → Tagged (twice (twice (twice (present (n:=n))))) true) where
  toFun T j := ⟨fun a b c => T.val (a,b,c) j,(accept_iff hf _).mp T.property j⟩
  invFun g := ⟨fun i j => (g j).val i.1 i.2.1 i.2.2, (accept_iff hf _).mpr fun j => (g j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem independent {X : Type} [Fintype X] (p : X → Bool)
    (eqv : Accepted f n ≃ (Corner → Tagged (twice (twice (twice p))) true)) :
    let q := Fintype.card X
    Fintype.card (Accepted f n) =
      (doubleCount ((q^2)^2) (doubleCount (q^2) (doubleCount q (Fintype.card (Tagged p true)))))^8 := by
  let _ : Fintype (Tagged (twice (twice (twice p))) true) := inferInstance
  rw [Fintype.card_congr eqv,Fintype.card_fun, show Fintype.card Corner = 8 by decide,
    twice_count,twice_count,twice_count]
  simp only [Fintype.card_fun,Fintype.card_bool]

theorem exact_count (hf : Odd f) (n : ℕ) :
    let q := 2^(2^n)
    Fintype.card (Accepted f n) =
      (doubleCount ((q^2)^2) (doubleCount (q^2) (doubleCount q (q-1))))^8 := by
  have h := independent (present (n:=n)) (splitColumns (n:=n) hf)
  rw [present_count,cell_size] at h
  exact h

/-- A linear-size family: compare the first two triples and check that
all n witness bits are zero. Exactly the diagonal cells are live. -/
def E (n : ℕ) : Table n :=
  fun i j w => easy () i j && decide (w = fun _ => false)

theorem project_E (n : ℕ) : project (E n) = easy () := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [project,decide_eq_true_eq]
  constructor
  · rintro ⟨w,h⟩
    exact (Bool.and_eq_true _ _).mp h |>.1
  · exact fun h => ⟨fun _ => false,by simp [E,h]⟩

theorem simple_accepts (hf : Odd f) (n : ℕ) : total f (project (E n)) = 1 := by
  rw [project_E]
  exact simple hf ()

end
end ProjectedDensity

#print axioms ProjectedDensity.density_bound
#print axioms ProjectedDensity.table_size
#print axioms ProjectedDensity.exact_count
#print axioms ProjectedDensity.simple_accepts

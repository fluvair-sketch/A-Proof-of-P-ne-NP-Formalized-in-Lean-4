import VLSingleStop

/-!
Transport the physical machine to one actual probe. Two fixed number
codes, 0 and 1, are final answers. Nothing has to inspect a report
list or translate the terminal machine configuration after evaluation.
The degree and the cardinality may both be enlarged independently.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open Complexity PNP PNP.TriangleSimulation ClockBridge
variable (P : OneHead)

abbrev Other := P.Cell ⊕ (Cell P × Cell P)
def place : Tile (Cell P) → Bool ⊕ Other P
  | .cell (.inr b) => .inl b
  | .cell (.inl c) => .inr (.inl c)
  | .pair c d => .inr (.inr (c,d))

theorem injective : Function.Injective (place P) := by
  rintro (⟨c|b⟩|⟨x,y⟩) (⟨d|z⟩|⟨v,w⟩) h <;> simp_all [place]

def digit (b : Bool) : ℕ := if b then 1 else 0
def index : Bool ⊕ Other P → ℕ
  | .inl b => digit b
  | .inr v => (Fintype.equivFin (Other P) v).val+2
def size := Fintype.card (Other P)+2

theorem bounded (a : Bool ⊕ Other P) : index P a < size P := by
  rcases a with (_|_)|v
  · unfold size;change 0<_ ;omega
  · unfold size;change 1<_ ;omega
  · exact Nat.add_lt_add_right (Fintype.equivFin (Other P) v).isLt _

theorem apart : Function.Injective (index P) := by
  rintro ((_ | _)|v) ((_ | _)|w) e <;> simp [index,digit,Fin.val_inj] at e ⊢ <;> first | omega | exact e

variable {m : ℕ}

def enc (h : size P≤m) (a : Tile (Cell P)) : Fin m :=
  ⟨index P (place P a),(bounded P _).trans_le h⟩

theorem faithful (h : size P≤m) : Function.Injective (enc P h) :=
  fun _ _ e => injective P (apart P (congrArg Fin.val e))

def back (h : size P≤m) : Fin m → Tile (Cell P) :=
  let _ : Nonempty (Tile (Cell P)) := ⟨.cell (.inr false)⟩
  Function.invFun (enc P h)

theorem undo (h : size P≤m) (a : Tile (Cell P)) : back P h (enc P h a)=a := by
  let _ : Nonempty (Tile (Cell P)) := ⟨.cell (.inr false)⟩
  exact Function.leftInverse_invFun (faithful P h) a

def table (h : size P≤m) : BinaryTable m where
  seed := fun s => enc P h (.cell (seed P s))
  op := fun a b => enc P h (product (step' P) (back P h a) (back P h b))

theorem result (h : size P≤m) (w : Word) (e : ℕ) (b : Bool)
    (hit : state P w (radius e w) 0=.inr b) :
    (Probe.mk e m (table P h)).answer w=digit b := by
  let r := radius e w
  have hom (a b : Tile (Cell P)) :
      (table P h).op (enc P h a) (enc P h b)=enc P h (product (step' P) a b) := by
    simp only [table,undo]
  have eq : apex (table P h).op r (initial (table P h).seed w)=
      enc P h (apex (product (step' P)) r (cells (initial (seed P) w))) :=
    apex_map _ _ _ hom _ _
  rw [apex_correct] at eq
  change (apex (table P h).op r (initial (table P h).seed w)).val=_
  change orbit (step (step' P)) r (initial (seed P) w) 0=.inr b at hit
  rw [eq,hit]
  rfl

/-- The state table is chosen before the input and before the final clock. -/
theorem compile {L : Language} (h : L∈Complexity.P) :
    ∃ M D : ℕ, 0<M ∧ 0<D ∧ ∀ m≥M, ∃ t : BinaryTable m,
      ∀ d≥D, ∀ w : Word, (Probe.mk d m t).answer w=digit (decide (w∈L)) := by
  obtain ⟨Q,d,pos,stable⟩ := physical h
  refine ⟨size Q,d,by unfold size;omega,pos,fun m le => ⟨table Q le,fun e big w =>
    result Q le w e _ (stable w (radius e w) ?_)⟩⟩
  exact Nat.pow_le_pow_right (by omega) big

theorem engine {L : Language} (h : L∈Complexity.P) :
    ∃ c : Probe, 0<c.degree ∧ ∀ w : Word, c.answer w=if w∈L then 1 else 0 := by
  obtain ⟨m,d,_,p,t⟩ := compile h
  obtain ⟨a,ok⟩ := t m le_rfl
  exact ⟨⟨d,m,a⟩,p,fun w => by simpa only [digit,decide_eq_true_eq] using ok d le_rfl w⟩

end
end VerifierLift.Single

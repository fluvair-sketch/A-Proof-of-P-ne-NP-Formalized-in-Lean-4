import STwist

namespace KnotRoundTrip.Next.Universal.Switch
open KnotRoundTrip.Next.Universal.Small (Tuple data Shade flux Test F fixes result Checks productWeight)
open scoped Classical
noncomputable section
variable {I : Type}
def lift (a : Code) : Word (Name I) := a.map (fun u => (Sum.inl u.1,u.2))
theorem lift_ok (a : Code) (v : Tuple I) : value (data v) (lift a)=value (reference v) a := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    change factor (data v) (.inl h.1,h.2)*value (data v) (lift t)=
      factor (reference v) h*value (reference v) t
    rw [ih]
    rfl

def before : Test I → Word (Name I)
  | .inl i => Tally.initial i
  | .inr _ => []
def during (l h : I → Bool) : Test I → Word (Name I)
  | .inl _ => []
  | .inr (i,j) => comm ((.inr i,true)::lift (select (l i) (h i))) [(j,true)]

variable (l h : I → Bool) (s : Bool) (u : Tuple I)
def effect (j : Test I) :=
  value (data (after s u)) (during l h j)*value (data u) (before j)
theorem initial (i : Fin 12) : effect l h s u (.inl i)=result (desired s l h) u (.inl i) := by
  rw [effect,during,show value (data (after s u)) ([]:Word (Name I))=1 from rfl,one_mul]
  exact Tally.effect (desired s l h) u (.inl i)

theorem tie (i : I) (j : Name I) : effect l h s u (.inr (i,j)) =
    Small.commutator (data (after s u) (.inr i)*label l h (after s u) i) (data (after s u) j) := by
  rw [effect,before,show value (data u) ([]:Word (Name I))=1 from rfl,mul_one,
    during,action]
  have w (v : Tuple I) : value (data v) ((.inr i,true)::lift (select (l i) (h i)))=
      data v (.inr i)*label l h v i := by
    change data v (.inr i)*value (data v) (lift (select (l i) (h i)))=_
    rw [lift_ok];rfl
  rw [w,show value (data (after s u)) [(j,true)]=data (after s u) j by simp [value,factor]]
  rfl

theorem balanced (j : Test I) (k : Name I) :
    linking k (before j)=0 ∧ linking k (during l h j)=0 := by
  rcases j with i|⟨i,j⟩
  · exact ⟨Tally.balanced (I:=I) (fun _ => 0) (.inl i) k,rfl⟩
  exact ⟨rfl,zero _ _ _⟩

theorem ok : (∀ j, effect l h s u j=1) ↔ Checks (desired s l h) u := by
  rw [← equivalent,success]
  constructor
  · intro v
    constructor
    · intro j
      have e := v (.inl j)
      rw [initial,Small.result,Small.trivial] at e
      exact e
    intro i j
    have e := v (.inr (i,j))
    rwa [tie,Small.trivial] at e
  rintro ⟨a,b⟩ (j|⟨i,j⟩)
  · rw [initial,Small.result,Small.trivial];exact a _
  rw [tie,Small.trivial];exact b _ _

theorem weight (j : Test I) :
    ((fixes (effect l h s u j)).card:F)=if effect l h s u j=1 then 1 else 0 := by
  rcases j with i|⟨i,j⟩
  · rw [initial,Small.local_value]
    simp only [Small.result,Small.trivial]
  rw [tie]
  have a := Small.right (data (after s u) (.inr i)*label l h (after s u) i) (after s u j)
  simp only [← Small.trivial] at a
  exact a

theorem measure [Fintype I] :
    (∏ j, ((fixes (effect l h s u j)).card:F))=productWeight (desired s l h) u := by
  simp_rw [weight]
  rw [Fintype.prod_boole,Small.filter]
  simp only [ok]

end
end KnotRoundTrip.Next.Universal.Switch

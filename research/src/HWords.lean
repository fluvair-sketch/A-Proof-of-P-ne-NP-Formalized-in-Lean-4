import HValid

/-! All extra test functions are balanced commutator words.
After suppressing just one distinguished meridian, every word
between the two switches evaluates to the identity in *any* group. -/
namespace KnotRoundTrip.Next.Universal.Hide
open Frame (joins)
open KnotRoundTrip.Next.Universal.Small (Tuple data flux F fixes Test)
open Switch (reference after)
open scoped Classical
noncomputable section
variable {I : Type} (n : ℕ) (f : ℕ → I) (l h : I → Bool)
def gw : Name I → Word (Name I)
  | .inl j => Switch.lift (track j)
  | .inr i => [(.inr i,true)]

def pre : Test I → Word (Name I)
  | .inl j => Tally.initial j
  | .inr (i,j) => if reserved n f i then comm [(.inr i,true),key 0] [(j,true)]
    else if j=.inr i then [] else comm [(.inr i,true)] (gw j)

def sensor (i : I) := comm (comm ((.inr i,true)::Switch.lift (Switch.select (l i) (h i)))
  (mask n f)) [key 2]

def post : Test I → Word (Name I)
  | .inl _ => []
  | .inr (i,j) => if reserved n f i then []
    else if j=.inr i then sensor n f l h i else []

theorem balanced (j : Test I) (i : Name I) :
    linking i (pre n f j)=0 ∧ linking i (post n f l h j)=0 := by
  rcases j with t|⟨a,b⟩
  · exact ⟨Tally.balanced (I:=I) (fun _ => 0) (.inl t) i,rfl⟩
  simp only [pre,post]
  split_ifs <;> constructor <;> first | rfl | exact zero _ _ _

theorem removed {G : Type} [Group G] (p : Name I → G) {k : ℕ} (hk : k<2^n)
    (off : p (.inr (f k))=1) (j : Test I) :
    value p (post n f l h j)=1 := by
  rcases j with a|⟨i,b⟩
  · rfl
  simp only [post]
  split
  · rfl
  split
  · exact vanish p (.inl (vanish p (.inr (erased n f p hk off))))
  rfl

theorem paper (v : Tuple I) (j : Name I) : value (data v) (gw j)=guide v j := by
  cases j with
  | inl a => exact Switch.lift_ok _ _
  | inr a => simp [gw,guide,value,factor]

theorem second (v : Tuple I) (i : I) :
    value (data v) (sensor n f l h i)=read n f l h v i := by
  have e : value (data v) ((.inr i,true)::Switch.lift (Switch.select (l i) (h i)))=
      data v (.inr i)*Switch.label l h v i := by
    change data v (.inr i)*value (data v) (Switch.lift (Switch.select (l i) (h i)))=_
    rw [Switch.lift_ok];rfl
  rw [sensor,about,about,e,show value (data v) [key 2]=reference v 2 by
    simp [value,factor,key,reference]]
  rfl

variable (s : Bool) (u : Tuple I)

def word (j : Test I) :=
  value (data (after s u)) (post n f l h j)*value (data u) (pre n f j)

theorem init (j : Fin 12) :
    word n f l h s u (.inl j)=Small.result (Switch.desired s l h) u (.inl j) := by
  rw [word,post,show value (data (after s u)) ([]:Word (Name I))=1 from rfl,one_mul]
  exact Tally.effect (Switch.desired s l h) u (.inl j)

theorem frozen {i : I} (e : reserved n f i) (j : Name I) :
    word n f l h s u (.inr (i,j))=
      Small.commutator (data u (.inr i)*reference u 0) (data u j) := by
  rw [word,post,pre,ite_eq_left e,ite_eq_left e,about]
  simp [value,key,factor,reference]

theorem openAt {i : I} (e : ¬reserved n f i) :
    word n f l h s u (.inr (i,.inr i))=read n f l h (after s u) i := by
  rw [word,post,pre,ite_eq_right e,ite_eq_right e,ite_eq_left rfl,ite_eq_left rfl,second]
  simp [value]

theorem other {i : I} (e : ¬reserved n f i) {j : Name I} (ne : j≠.inr i) :
    word n f l h s u (.inr (i,j))=Small.commutator (data u (.inr i)) (guide u j) := by
  rw [word,post,pre,ite_eq_right e,ite_eq_right e,ite_eq_right ne,ite_eq_right ne,about,paper]
  simp [value,factor]

end
end KnotRoundTrip.Next.Universal.Hide

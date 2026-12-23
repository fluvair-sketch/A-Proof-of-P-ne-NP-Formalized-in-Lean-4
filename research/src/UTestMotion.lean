import UStrand

/-! A tester is physically routed over the intervening strands, then
executes the indicated meridian and returns over the same interval.
When its initial type is passive no intervening colour changes. -/
namespace KnotRoundTrip.Next.Universal.Tester
open KnotRoundTrip.Next.Universal.Small (Shade flux live op move)
open Strand (Path run hit)
open scoped Classical
noncomputable section

variable {I J : Type}
abbrev Routes (I J : Type) := J → I → List (I ⊕ J)
abbrev Data (I : Type) := I → Shade
def glue (x : Data I) (z : Data J) : Data (I ⊕ J) := Sum.elim x z
def save (z : Data J) (j : J) (v : Shade) : Data J :=
  fun k => if k=j then v else z k

theorem saved (z : Data J) (j : J) (v : Shade) : save z j v j=v := by simp [save]
theorem same (z : Data J) (j : J) (v w : Shade) : save (save z j v) j w=save z j w := by
  funext k;by_cases h : k=j <;> simp [save,h]
theorem reset (z : Data J) (j : J) : save z j (z j)=z := by
  funext k;by_cases h : k=j <;> simp [save,h]
theorem remains (p : S) (x : Shade) : live (move p x)=live x := by cases x <;> rfl

def walk (j : J) (l : List (I ⊕ J)) : Path (I ⊕ J) := l.map (fun k => (.inr j,k))

variable (x : Data I) (z : Data J) (j : J)
theorem harmless (h : live (z j)=false) (i : I ⊕ J) :
    hit (.inr j,i) (glue x z)=glue x z := by
  have e (u : Shade) : op (z j) u=u := by
    cases t : z j with
    | inl a => rw [t] at h;contradiction
    | inr a => exact Small.over a u
  funext k
  rw [hit]
  split
  · exact e _
  rfl
theorem pass (h : live (z j)=false) (l : List (I ⊕ J)) :
    run (walk j l) (glue x z)=glue x z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [show walk j (i::l)=(.inr j,i)::walk j l from rfl,Strand.cons,ih,harmless _ _ _ h]

theorem receive (i : I) :
    hit (.inl i,.inr j) (glue x z)=glue x (save z j (move (flux (x i)) (z j))) := by
  funext k
  cases k with
  | inl k => simp [hit,glue]
  | inr k =>
    by_cases e : k=j <;> simp [hit,glue,save,e,op]

variable (r : Routes I J)
def single (j : J) (i : I) (positive : Bool) : Path (I ⊕ J) :=
  let w := walk j (r j i)
  let u : Path (I ⊕ J) := [(.inr j,.inl i),(.inl i,.inr j)]
  w.reverse ++ (if positive then u else u.reverse) ++ w

theorem meridian (h : live (z j)=false) (i : I) (b : Bool) :
    run (single r j i b) (glue x z) =
      glue x (save z j (move (factor (fun k => flux (x k)) (i,b)) (z j))) := by
  let s := save z j (move (flux (x i)) (z j))
  have hp : live (s j)=false := by rw [show s j=_ from saved z j _,remains,h]
  have back : run (walk j (r j i)).reverse (glue x s)=glue x s := by
    have u := Strand.reverse (walk j (r j i)) (glue x s)
    rwa [pass _ _ _ hp] at u
  have inv : (flux (x i))⁻¹=flux (x i) :=
    (mul_left_cancel (a:=flux (x i)) ((mul_inv_cancel _).trans (Small.square _).symm))
  unfold single;dsimp only
  simp only [Strand.cat,pass _ _ _ h]
  cases b
  · simp only [Bool.false_eq_true,ite_false,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,Strand.cons,Strand.nil,factor,inv]
    rw [harmless _ _ _ h,receive];exact back
  simp only [ite_true,Strand.cons,Strand.nil,factor]
  rw [receive,harmless _ _ _ hp]
  exact back

def block (j : J) (w : Word I) := w.flatMap (fun a => single r j a.1 a.2)

theorem evaluate (h : live (z j)=false) (w : Word I) :
    run (block r j w) (glue x z)=
      glue x (save z j (move (value (fun k => flux (x k)) w) (z j))) := by
  induction w with
  | nil => simp [block,value,Small.idle,reset]
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    let s := save z j (move (value (fun k => flux (x k)) w) (z j))
    have hp : live (s j)=false := by rw [show s j=_ from saved z j _,remains,h]
    rw [show block r j ((i,b)::w)=single r j i b++block r j w from rfl,
      Strand.cat,ih,meridian _ _ _ _ hp]
    unfold s
    rw [saved,same,Small.times]
    rfl

end
end KnotRoundTrip.Next.Universal.Tester

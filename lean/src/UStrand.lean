import UClosed

/-! Named crossings. Endpoints keep their labels when exchanging
positions. Each letter records (over,under). Since the quandle is
involutory, reversal uses the same labelled crossing. The rightmost
letter acts first. -/
namespace KnotRoundTrip.Next.Universal.Strand
open KnotRoundTrip.Next.Universal.Small (Shade flux op move)
open scoped Classical
noncomputable section
variable {I : Type}
abbrev Mark (I : Type) := I × I
abbrev Row (I : Type) := I → Shade
abbrev Path (I : Type) := List (Mark I)

def hit (a : Mark I) (x : Row I) : Row I :=
  fun j => if j=a.2 then op (x a.1) (x j) else x j
def run (w : Path I) (x : Row I) := w.foldr hit x

@[simp] theorem nil (x : Row I) : run [] x=x := rfl
@[simp] theorem cons (a : Mark I) (w : Path I) (x : Row I) :
    run (a::w) x=hit a (run w x) := rfl
theorem cat (u v : Path I) (x : Row I) : run (u++v) x=run u (run v x) := List.foldr_append

theorem top (a : Mark I) (x : Row I) : hit a x a.1=x a.1 := by
  by_cases e : a.1=a.2 <;> simp [hit,e,Small.idem]

theorem cancel (a : Mark I) (x : Row I) : hit a (hit a x)=x := by
  funext i
  rw [hit,top]
  by_cases h : i=a.2 <;> simp [hit,h,Small.twice]

theorem reverse (w : Path I) (x : Row I) : run w.reverse (run w x)=x := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.reverse_cons,cat,cons,cons,nil,cancel,ih]

def Abel (x : Row I) := ∀ i j, Frame.joins (flux (x i)) (flux (x j))
variable {x : Row I}

theorem keeps (q : Abel x) (a : Mark I) (j : I) : flux (hit a x j)=flux (x j) := by
  rw [hit]
  split
  · rw [Small.op,Small.tracks]
    exact (Frame.fix _ _).mpr (q _ _)
  rfl

theorem steady (h : Abel x) (w : Path I) : Abel (run w x) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    intro i j
    rw [cons,keeps ih,keeps ih]
    exact ih _ _

theorem interchange (q : Abel x) (a b : Mark I) : hit a (hit b x)=hit b (hit a x) := by
  funext i
  conv_lhs => rw [hit,Small.op,keeps q]
  conv_rhs => rw [hit,Small.op,keeps q]
  simp only [hit,Small.op]
  by_cases u : i=a.2 <;> by_cases v : i=b.2
  · simp only [ite_eq_left u,ite_eq_left v,Small.times]
    rw [show flux (x a.1)*flux (x b.1)=flux (x b.1)*flux (x a.1) from q _ _]
  · simp only [ite_eq_left u,ite_eq_right v]
  · simp only [ite_eq_right u,ite_eq_left v]
  · simp only [ite_eq_right u,ite_eq_right v]

theorem moveOne (q : Abel x) (a : Mark I) (w : Path I) :
    run w (hit a x)=hit a (run w x) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [cons,cons,ih,interchange (steady q w)]

theorem commute (q : Abel x) (u v : Path I) : run u (run v x)=run v (run u x) := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [cons,cons,moveOne (steady q v),ih]

def bracket (u v : Path I) := u++v++u.reverse++v.reverse
theorem quiet (q : Abel x) (u v : Path I) : run (bracket u v) x=x := by
  rw [bracket,cat,cat,cat,commute (steady q v.reverse) v u.reverse]
  simp only [show ∀ (w : Path I) (x : Row I), run w (run w.reverse x)=x from
    fun w x => by simpa only [List.reverse_reverse] using reverse w.reverse x]

theorem shifted (p : S) (w : Path I) (x : Row I) :
    run w (move p ∘ x)=move p ∘ run w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [cons,cons,ih]
    funext i
    simp only [Function.comp_apply,hit]
    by_cases h : i=a.2
    · rw [ite_eq_left h,ite_eq_left h,Small.op,Small.op,Small.tracks,Small.times,Small.times,
        conj,inv_mul_cancel_right]
    rw [ite_eq_right h,ite_eq_right h]

theorem inject (p : S) : Function.Injective (move p) := by
  intro a b e
  simpa only [Small.times,inv_mul_cancel,Small.idle] using congrArg (move p⁻¹) e

end
end KnotRoundTrip.Next.Universal.Strand

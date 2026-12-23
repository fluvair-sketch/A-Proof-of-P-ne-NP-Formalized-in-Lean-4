import HStamp

/-! A balanced tree. The interpretation in an arbitrary group is
trivial if any leaf is trivial. The size is quadratic in the number
of leaves. -/
namespace KnotRoundTrip.Next.Universal.Hide
open Switch (lift)
open KnotRoundTrip.Next.Universal.Small (Tuple data commutator)
open scoped Classical
noncomputable section
variable {I G : Type} [Group G]

def act (u v : Word I) := u++v++opposite u
theorem eval (f : I → G) (u v : Word I) : value f (act u v)=conj (value f u) (value f v) := by
  rw [act,join,join,reverse,conj]
theorem off {v : Word I} (f : I → G) (u : Word I) (h : value f v=1) :
    value f (act u v)=1 := by simp [eval,h,conj]
theorem vanish {v w : Word I} (f : I → G) (h : value f v=1 ∨ value f w=1) :
    value f (comm v w)=1 := by
  rw [action]
  rcases h with h|h <;> simp [h]

def combine (u v : Word (Name I)) :=
  act (lift one) (comm u (act (lift rot4) v))
def gate (i : I) : Word (Name I) := comm (lift one) [(.inr i,true)]
def leaf (i : I) := gate i++act (lift rot) (gate i)

def tree : ℕ → (ℕ → I) → Word (Name I)
  | 0,f => leaf (f 0)
  | n+1,f => combine (tree n f) (tree n (fun k => f (2^n+k)))

def mask (n : ℕ) (f : ℕ → I) := act (lift rot4) (tree n f)

theorem dies (n : ℕ) (f : ℕ → I) (p : Name I → G) {k : ℕ}
    (lim : k<2^n) (hit : p (.inr (f k))=1) : value p (tree n f)=1 := by
  induction n generalizing k f with
  | zero =>
    obtain rfl : k=0 := by rw [pow_zero] at lim;omega
    have g : value p (gate (f 0))=1 := vanish _ (.inr (by simp [value,factor,hit]))
    rw [tree,leaf,join,g,off _ _ g,one_mul]
  | succ n ih =>
    rw [tree,combine]
    apply off
    apply vanish
    by_cases h : k<2^n
    · exact .inl (ih f h hit)
    · right;apply off
      apply ih _ (k:=k-2^n)
      · rw [pow_succ] at lim;omega
      simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using hit

theorem erased (n : ℕ) (f : ℕ → I) (p : Name I → G) {k : ℕ}
    (lim : k<2^n) (hit : p (.inr (f k))=1) : value p (mask n f)=1 :=
  off _ _ (dies n f p lim hit)

theorem size_combine (u v : Word (Name I)) :
    (combine u v).length=2*u.length+2*v.length+118 := by
  have a : (lift (I:=I) one).length=17 := rfl
  have b : (lift (I:=I) rot4).length=21 := rfl
  simp only [combine,act,comm,opposite,List.length_append,List.length_map,List.length_reverse,a,b]
  omega

theorem size_leaf (i : I) : (leaf i).length=78 := rfl
theorem length (n : ℕ) (f : ℕ → I) : 3*(tree n f).length+118=352*4^n := by
  induction n generalizing f with
  | zero => rw [tree,size_leaf];decide
  | succ n ih =>
    have u := ih f
    have v := ih (fun k => f (2^n+k))
    rw [tree,size_combine,pow_succ];omega

theorem bound (n : ℕ) (f : ℕ → I) : (mask n f).length≤121*(2^n)^2 := by
  have h := length n f
  have b : (lift (I:=I) rot4).length=21 := rfl
  have pow : (2^n)^2=(4:ℕ)^n := by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl
  simp only [pow,mask,act,opposite,List.length_append,List.length_map,List.length_reverse,b]
  have pos : 0<4^n := by positivity
  omega

end
end KnotRoundTrip.Next.Universal.Hide

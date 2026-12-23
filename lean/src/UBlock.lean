import UStrand

/-! A paired register may be brought to either side of a control.
The route is reversed after the four crossings. These lemmas cover
*all* intervening lists, in particular the physical interval. -/
namespace KnotRoundTrip.Next.Universal.Strand
open KnotRoundTrip.Next.Universal.Small (Shade flux op move)
open scoped Classical
noncomputable section
variable {I J : Type}

def put (a b : I) (x : Row I) (z : Shade) : Row I :=
  fun i => if i=a ∨ i=b then z else x i
def carry (a b i : I) : Path I := [(b,i),(a,i)]
def pairOver (a b : I) (v : List I) := v.flatMap (carry a b)
def travel (a b : I) (near : Bool) (v : List I) :=
  if near then pairOver a b v else pairOver b a v
def takeUnder (a b c : I) : Path I := [(c,b),(c,a)]

def around (a b c : I) (near : Bool) (v : List I) :=
  let route := travel a b near v
  let core := if near then carry b a c ++ takeUnder a b c
    else takeUnder a b c ++ carry b a c
  route.reverse ++ core ++ route

theorem same (a b : I) (x : Row I) (z : Shade) :
    put a b x z a=put a b x z b := by simp [put]

theorem carry_eq {a b : I} {x : Row I} (h : x a=x b) (i : I) : run (carry a b i) x=x := by
  have e : hit (a,i) x=hit (b,i) x := by funext j;simp only [hit,h]
  rw [carry,cons,cons,nil,e,cancel]

theorem route_eq {a b : I} {x : Row I} (h : x a=x b) (v : List I) :
    run (pairOver a b v) x=x := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [show pairOver a b (i::v)=carry a b i++pairOver a b v from rfl,cat,ih,carry_eq h]

theorem slide (a b : I) (x : Row I) (z : Shade) (side : Bool) (v : List I) :
    run (travel a b side v) (put a b x z)=put a b x z := by
  unfold travel
  split
  · exact route_eq (same _ _ _ _) _
  exact route_eq (same _ _ _ _).symm _

theorem slide_back (a b : I) (x : Row I) (z : Shade) (side : Bool) (v : List I) :
    run (travel a b side v).reverse (put a b x z)=put a b x z := by
  have u := reverse (travel a b side v) (put a b x z)
  rwa [slide] at u

theorem under {a b c : I} (ab : a≠b) (ca : c≠a) (cb : c≠b) (x : Row I) (z : Shade) :
    run (takeUnder a b c) (put a b x z)=put a b x (op (x c) z) := by
  funext i
  by_cases p : i=a
  · subst i;simp [takeUnder,hit,ab,ca,cb,put]
  by_cases q : i=b
  · subst i;simp [takeUnder,hit,ab.symm,ca,cb,put]
  simp [takeUnder,hit,p,q,put]

theorem physical {a b c : I} (ab : a≠b) (ca : c≠a) (cb : c≠b)
    (x : Row I) (z : Shade) (side : Bool) (v : List I) :
    run (around a b c side v) (put a b x z)=put a b x (op (x c) z) := by
  unfold around
  dsimp only
  simp only [cat,slide]
  split
  · rw [cat,under ab ca cb,carry_eq (same _ _ _ _).symm,slide_back]
  rw [cat,carry_eq (same _ _ _ _).symm,under ab ca cb,slide_back]

structure Route (I : Type) where
  west : I → I → Bool
  gap : I → I → List I

variable (r : Route I) (a b : I) (pick : J → I)
def letter (c : J × Bool) :=
  let i := pick c.1
  let l := around a b i (r.west a i) (r.gap a i)
  if c.2 then l else l.reverse

def combine (w : Word J) : Path I := w.flatMap (letter r a b pick)

theorem letter_read (x : Row I) (z : Shade) (u : J × Bool)
    (ab : a≠b) (ca : pick u.1≠a) (cb : pick u.1≠b) :
    run (letter r a b pick u) (put a b x z)=
      put a b x (move (factor (fun i => flux (x (pick i))) u) z) := by
  cases u with
  | mk c s =>
    cases s with
    | true => exact physical ab ca cb _ _ _ _
    | false =>
      let y := move (flux (x (pick c)))⁻¹ z
      have e : op (x (pick c)) y=z := by rw [op];unfold y;rw [Small.times,mul_inv_cancel,Small.idle]
      let l := around a b (pick c) (r.west a (pick c)) (r.gap a (pick c))
      have q : run l (put a b x y)=put a b x z := (physical ab ca cb _ _ _ _).trans (by rw [e])
      have t := reverse l (put a b x y)
      rw [q] at t
      exact t

theorem read (x : Row I) (z : Shade) (w : Word J)
    (ab : a≠b) (ok : ∀ u∈w, pick u.1≠a ∧ pick u.1≠b) :
    run (combine r a b pick w) (put a b x z)=
      put a b x (move (value (fun i => flux (x (pick i))) w) z) := by
  induction w with
  | nil => simp [combine,value,Small.idle]
  | cons u w ih =>
    obtain ⟨ca,cb⟩ := ok u (List.mem_cons_self ..)
    have bound := fun (v : J × Bool) (p : v∈w) => ok v (List.mem_cons_of_mem _ p)
    rw [show combine r a b pick (u::w)=letter r a b pick u++combine r a b pick w from rfl,
      cat, ih bound,letter_read _ _ _ _ _ _ _ ab ca cb,Small.times]
    rfl

end
end KnotRoundTrip.Next.Universal.Strand

import SeamAddress

/-! Order preservation is for all native candidates, with no
restriction to canonical pairs. The high and low groups compare
at the third payload bit. Within the low group the changed bit
has a common old value and a common new value, on every word. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

open Shores (payload side span)
open Thread (candidate)
variable {u a b : W}

theorem cs (a : Bool) (u v : W) : a::u≤a::v ↔ u≤v := by
  rw [←not_lt,List.cons_lt_cons_self,not_lt]
theorem step_le (a b : Bool) (u v : W) : a::u≤b::v ↔ a<b ∨ a=b ∧ u≤v := by
  cases a <;> cases b
  · simp [cs]
  · exact iff_of_true (le_of_lt (List.Lex.rel (by decide : false<true))) (.inl (by decide))
  · exact iff_of_false (not_le_of_gt (List.Lex.rel (by decide : false<true))) (by simp)
  simp [cs]

theorem toggle_le (k : ℕ) (s t : W) (l : k<u.length) (m : k<v.length)
    (b : Assignment.get u k=Assignment.get v k) :
    doubleBits (toggleAt k u)++s ≤ doubleBits (toggleAt k v)++t ↔
    doubleBits u++s ≤ doubleBits v++t := by
  induction k generalizing u v with
  | zero =>
    rcases u with _|⟨x,u⟩
    · contradiction
    rcases v with _|⟨y,v⟩
    · contradiction
    change x=y at b;subst y
    simp [toggleAt,doubleBits_cons,cs]
  | succ k ih =>
    rcases u with _|⟨x,u⟩
    · contradiction
    rcases v with _|⟨y,v⟩
    · contradiction
    have e := ih (u:=u) (v:=v) (Nat.lt_of_succ_lt_succ l) (Nat.lt_of_succ_lt_succ m) b
    simp only [toggleAt,doubleBits_cons,List.cons_append,step_le,e]

theorem format (h : proofAt G d z v) :
    ∃ r, v=true::true::Spot.wire v::r := by
  have p := (Flags.original _ _ _).mp ((Flags.logic _ _ _ _).mp ((certificate _ _ _ _).mp h).2.1).1
  have f : Assignment.get v 0=true := p.1.2
  have g : Assignment.get v 1=true := p.1.1
  have l : 2<v.length := by
    by_contra! e
    have u : Spot.wire v=false := Assignment.get_of_length_le e
    have q := (forced h u).1
    have j := (far G z).1;omega
  rcases v with _|⟨x,_|⟨y,_|⟨b,v⟩⟩⟩
  · contradiction
  · contradiction
  · contradiction
  change x=true at f;change y=true at g;subst x;subst y
  exact ⟨v,rfl⟩

theorem decode_form (u : side a=true) :
    a=true::(doubleBits (payload a)++Spot.tailBits (a.drop 1)) := by
  cases a with
  | nil => contradiction
  | cons b t =>
    change b=true at u;subst b
    exact congrArg (List.cons true) (Spot.factor t).1.symm

theorem low_lt (p : proofAt G d z (payload a)) (q : proofAt G d z (payload b))
    (f : side a=true) (h : side b=true) (u : Spot.wire (payload a)=false)
    (t : Spot.wire (payload b)=true) : a<b := by
  obtain ⟨v,x⟩ := format p
  obtain ⟨w,y⟩ := format q
  rw [u] at x;rw [t] at y
  apply (decode_form f).trans_lt
  apply LT.lt.trans_eq _ (decode_form h).symm
  rw [x,y]
  simp [doubleBits_cons,List.cons_lt_cons_iff]

theorem positives (p : candidate (text G d z) a) (q : candidate (text G d z) b)
    (f : side a=true) (h : side b=true) :
    perm G z a≤perm G z b ↔ a≤b := by
  have s := ((corridor f).mp p).2
  have t := ((corridor h).mp q).2
  have cmp {u v} (j : candidate (text G d z) u) (k : candidate (text G d z) v)
      (l : side u=true) (r : side v=true) (a0 : Spot.wire (payload u)=false)
      (b1 : Spot.wire (payload v)=true) : u<v ∧ perm G z u<perm G z v := by
    have g := ((corridor l).mp j).2
    have m := ((corridor r).mp k).2
    have e := (head G z u).trans l
    have a := (head G z v).trans r
    exact ⟨low_lt g m l r a0 b1,
      low_lt ((corridor e).mp ((transports _ _ _ _).mp j)).2
        ((corridor a).mp ((transports _ _ _ _).mp k)).2 e a
        (by rw [addresses _ _ l,signal,a0]) (by rw [addresses _ _ r,signal,b1])⟩
  cases v : Spot.wire (payload a) <;> cases w : Spot.wire (payload b)
  · obtain ⟨a0,u⟩ := forced s v
    obtain ⟨b0,k⟩ := forced t w
    have b1 := toggle_le _ (Spot.tailBits (a.drop 1)) (Spot.tailBits (b.drop 1))
       a0 b0 (u.trans k.symm)
    have e (x : W) (g : side x=true) (l : Spot.wire (payload x)=false) :
        perm G z x=true::(doubleBits (toggleAt (post G z) (payload x))++Spot.tailBits (x.drop 1)) := by
      rw [perm,ite_eq_left g,body,rewriteWord,ite_eq_right (show Spot.wire (pairFst (x.drop 1))≠true
        from by change Spot.wire (payload x)≠true;rw [l];decide)];rfl
    have m : a≤b ↔ doubleBits (payload a)++Spot.tailBits (a.drop 1)≤
        doubleBits (payload b)++Spot.tailBits (b.drop 1) := by
      conv_lhs => rw [decode_form f,decode_form h]
      exact cs _ _ _
    rw [e a f v,e b h w,m]
    exact (cs _ _ _).trans b1
  · have x := cmp p q f h v w;exact iff_of_true x.2.le x.1.le
  · have x := cmp q p h f w v;exact iff_of_false (not_le_of_gt x.2) (not_le_of_gt x.1)
  rw [untouched _ _ v,untouched _ _ w]

theorem order (p : candidate (text G d z) a) (q : candidate (text G d z) b) :
    perm G z a≤perm G z b ↔ a≤b := by
  have l : 0<a.length := by rw [p.1,span];omega
  have r : 0<b.length := by rw [q.1,span];omega
  cases f : side a <;> cases h : side b
  · simp [perm,f,h]
  · exact iff_of_true (Thread.preferred ((head _ _ _).trans f)
      ((head _ _ _).trans h) (by rwa [same_size])).le (Thread.preferred f h l).le
  · exact iff_of_false (not_le_of_gt (Thread.preferred ((head _ _ _).trans h)
      ((head _ _ _).trans f) (by rwa [same_size]))) (not_le_of_gt (Thread.preferred h f r))
  exact positives p q f h

end
end KnotRoundTrip.Next.Seam

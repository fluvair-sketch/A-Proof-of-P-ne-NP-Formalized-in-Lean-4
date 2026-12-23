import HPanel

/-! A policy can switch between both devices after any finite history.
It receives the entire previous vectors of responses. The construction
is causal without any memory, uniformity or computational bound on such
a policy. A fresh boundary is selected as a batch, not by an unlimited
sequence of additional queries on the same boundary. -/
namespace KnotRoundTrip.Next.Switch
open DoubleRail OpenRail RingPlay
open scoped Classical
noncomputable section

structure Receipt where
  picked : Request
  railAt : Vertex → Option Reading
  ringAt : Seed → Site → Option Star

def log (u : Schedule) (m : ℕ) : Receipt where
  picked := u m
  railAt v := if seeRail (u m) m v then some (DoubleRail.read (ray (route u)) v) else none
  ringAt s v := if seeRing (u m) m v then some (star (mask u) s v.1 v.2) else none

theorem route_prefix {u v : Schedule} {n : ℕ} (h : ∀ j≤n,u j=v j) (b : Bool) :
    half (route u) n b=half (route v) n b := by
  have hi : reach n b ≤ 2*n+2 := by unfold reach;split <;> omega
  have old (i) (r : i<2*n+2) : route u i=route v i := by
    unfold route;rw [h _ (by omega)]
  unfold half path
  congr 1
  funext i a c
  by_cases t : i<reach n b
  · have e : source (route u) i=source (route v) i := by
      cases i
      · rfl
      · exact old _ (by omega)
    rw [DoubleRail.edge,DoubleRail.edge,e,old _ (by omega)]
  simp [t]

theorem fork_prefix {u v : Schedule} {n : ℕ} (h : ∀ j≤n,u j=v j) (s : Seed)
    (k : ℤ) (a : Bool) (l : k≤(↑(n+1:ℕ):ℤ)) :
    star (mask u) s k a=star (mask v) s k a := by
  have t (i) (r : i≤n+1) : mask u i=mask v i := by
    unfold mask;rw [h _ (by omega)]
  simp only [OpenRail.star,OpenRail.edge,rung,ReturnChoice.before t s _ l,
    ReturnChoice.before t s (k-1) (by omega)]

theorem causal {u v : Schedule} {n : ℕ} (h : ∀ j≤n,u j=v j) : log u n=log v n := by
  have a : (log u n).railAt=(log v n).railAt := by
    funext x
    simp only [log,h n le_rfl]
    split
    · rename_i t
      have ok : seeRail (u n) n x := by rw [h _ le_rfl];exact t
      rw [← rail u le_rfl false x ok,← rail v le_rfl false x t,route_prefix h]
    rfl
  have b : (log u n).ringAt=(log v n).ringAt := by
    funext s x
    simp only [log,h n le_rfl]
    split
    · rename_i t
      rw [fork_prefix h s x.1 x.2 t.1.2]
    rfl
  have ext (x y : Receipt) (p : x.picked=y.picked) (r : x.railAt=y.railAt)
      (s : x.ringAt=y.ringAt) : x=y := by
    cases x;cases y;simp_all only [Receipt.mk.injEq,and_self]
  exact ext _ _ (h n le_rfl) a b

abbrev Policy := (n : ℕ) → (Fin n → Receipt) → Request
def pad {n : ℕ} (f : Fin n → Request) : Schedule :=
  fun i => if h : i<n then f ⟨i,h⟩ else ⟨false,false,false⟩
def play (A : Policy) (n : ℕ) : Request :=
  A n (fun i => log (pad (fun j : Fin n => play A j.val)) i.val)
termination_by n

theorem adapt (A : Policy) (n : ℕ) :
    play A n=A n (fun i => log (play A) i.val) := by
  have past (i : Fin n) :
      log (pad (fun j : Fin n => play A j.val)) i.val=log (play A) i.val := by
    apply causal
    intro j le
    rw [pad,dite_eq_left (le.trans_lt i.isLt)]
  conv => lhs;rw [play]
  rw [funext past]

theorem unique (A : Policy) (u : Schedule)
    (h : ∀ n, u n=A n (fun i => log u i.val)) : u=play A := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h n,adapt]
    apply congrArg (A n)
    funext i
    exact causal fun j le => ih j (le.trans_lt i.isLt)

def realizes (u : Schedule) (n : ℕ) (b : Bool) :=
  ∀ m≤n,
  (∀ v, seeRail (u m) m v →
      (log u m).railAt v=some (DoubleRail.read (half (route u) n b) v)) ∧
  (∀ s v, seeRing (u m) m v →
      (log u m).ringAt s v=some (logLine (mask u) s (n+1) b v.1 v.2))

theorem replay (u : Schedule) (n : ℕ) (b : Bool) : realizes u n b := by
  intro m le
  constructor
  · intro v ok
    simp only [log,ite_eq_left ok,rail u le b v ok]
  intro s v ok
  simp only [log,ite_eq_left ok,ring u le b s v ok]
end
end KnotRoundTrip.Next.Switch

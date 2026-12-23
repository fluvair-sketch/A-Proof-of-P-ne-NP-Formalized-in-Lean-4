import ScreenCompare

/-! One trajectory, one clock and one printed board. Each observation
uses the same horizontal switch, and one of the genuinely printed
splitter variables. All desired equal-length sequences of signs
can be realized simultaneously at every time. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

def sideBySide (x y : Pair) := x.1 2=y.1 2 ∧ x.2 2=y.2 2
def looks (i : ℕ) (x y : Pair) :=
  sideBySide x y ∧ x.1 i=y.1 i ∧ x.2 i=y.2 i

theorem same_x (w : W) (s : Bool) {l k : B2.Diagram} (h : l.length=k.length) (t : I) :
    sideBySide (follow w s l t) (follow w s k t) := by
  induction l generalizing s k t with
  | nil =>
    have e : k=[] := List.eq_nil_of_length_eq_zero h.symm
    subst k;exact ⟨rfl,rfl⟩
  | cons a l ih =>
    cases k with
    | nil => simp at h
    | cons b k =>
      change sideBySide (((leg w s a).trans (follow w (!s) l)) t)
        (((leg w s b).trans (follow w (!s) k)) t)
      rw [_root_.Path.trans_apply,_root_.Path.trans_apply]
      split
      · cases s <;> simp [sideBySide,leg,u,v,original,sheet_switch,pathL,pathR]
      exact ih _ (Nat.succ.inj h) _

theorem same_end (s : Bool) {l k : B2.Diagram} (h : l.length=k.length) :
    finish s l=finish s k := parity.mpr (by rw [B2.endpoint,B2.endpoint,h])

def port (w : W) (j : ℕ) := start (Z w) ≤ j ∧ j < start (Z w)+w.length+1
def combine (w : W) (f : ℕ → Space) : Space := fun j =>
  if port w j then f (j-start (Z w)) j else f 0 j
def combine2 (w : W) (q : ℕ → Pair) : Pair :=
  (combine w (fun i => (q i).1),combine w (fun i => (q i).2))

theorem low (w : W) {j : ℕ} (p : j≤3) : ¬port w j := by unfold port start;omega

theorem component (w : W) (f : ℕ → Space) (i : ℕ) (h : i < w.length+1) :
    combine w f (site (Z w) i) = f i (site (Z w) i) := by
  have u : port w (site (Z w) i) := by unfold port site;omega
  rw [combine,ite_eq_left u,show site (Z w) i-start (Z w)=i by unfold site;omega]

theorem comp_c (w : W) {f : ℕ → I → Space} (c : ∀ i, Continuous (f i)) :
    Continuous (fun t => combine w (fun i => f i t)) := by
  refine continuous_pi fun k => ?_
  by_cases u : port w k
  · simp only [combine,ite_eq_left u];exact (continuous_apply _).comp (c _)
  simp only [combine,ite_eq_right u];exact (continuous_apply _).comp (c _)

theorem comp_ok (w : W) {f : ℕ → Space} (o : ∀ i, i < w.length+1 → block w (f i)) :
    block w (combine w f) := by
  have base := o 0 (by omega)
  have atK (k : ℕ) (m : port w k) : block w (f (k-start (Z w))) :=
    o _ (by unfold port at m;omega)
  refine ⟨fun k => ?_,?_,?_,?_,fun k a b => ?_⟩
  · rw [combine];split
    · rename_i h;exact (atK _ h).1 _
    exact base.1 k
  · rw [combine,ite_eq_right (low _ (by decide))];exact base.2.1
  · rw [combine,ite_eq_right (low _ (by decide))];exact base.2.2.1
  · rw [combine,ite_eq_right (low _ (by decide))];exact base.2.2.2.1
  rw [combine];split
  · rename_i h;exact (atK _ h).2.2.2.2 k a b
  exact base.2.2.2.2 k a b

theorem constant_data (w : W) {q : ℕ → Pair} {p : Pair} (h : ∀ i, i < w.length+1 → q i=p) :
    combine2 w q=p := by
  have l := h 0 (by omega)
  apply Prod.ext <;> funext k <;> simp only [combine2,combine] <;> split
  all_goals first | rw [l] | (rw [h _ (by unfold port at *;omega)])

def united (w : W) (s : Bool) (V : ℕ → B2.Diagram) (t : I) :=
  combine2 w (fun i => walk w (site (Z w) i) s (V i) t)

theorem united_c (w : W) (s : Bool) (V : ℕ → B2.Diagram) :
    Continuous (united w s V) := by
  exact (comp_c w (f:=fun i t => (walk w (site (Z w) i) s (V i) t).1)
    (fun _ => (walk_cont _ _ _ _).fst)).prodMk
    (comp_c w (f:=fun i t => (walk w (site (Z w) i) s (V i) t).2)
      (fun _ => (walk_cont _ _ _ _).snd))

theorem used_axis (w : W) {i : ℕ} (h : i < w.length+1) : axis w (site (Z w) i) :=
  ⟨position _ _,.inl (used h).2.1⟩

def sync (w : W) (V : ℕ → B2.Diagram) :=
  ∀ i, i < w.length+1 → (V i).length=(V 0).length

theorem united_ends {w : W} (s : Bool) {V : ℕ → B2.Diagram} (p : sync w V) :
    united w s V 0=pairAt s ∧ united w s V 1=pairAt (finish s (V 0)) := by
  constructor
  · exact constant_data _ (fun i _ => (ends _ _ _ _).1)
  apply constant_data
  intro i h
  rw [(ends _ _ _ _).2,same_end s (p i h)]

theorem corresponds {w : W} (s : Bool) {V : ℕ → B2.Diagram} (p : sync w V)
    (i : ℕ) (h : i < w.length+1) (t : I) :
    looks (site (Z w) i) (united w s V t) (walk w (site (Z w) i) s (V i) t) := by
  refine ⟨?_,component w (fun r => (walk w (site (Z w) r) s (V r) t).1) i h,
    component w (fun r => (walk w (site (Z w) r) s (V r) t).2) i h⟩
  have u : ¬port w 2 := low _ (by decide)
  simp only [sideBySide,united,combine2,combine,ite_eq_right u,walk,Function.comp_apply,
    record,swapHeight,sheet_switch]
  exact same_x w s (p i h).symm t

end
end KnotRoundTrip.Next.Spot.Ordered.Screen

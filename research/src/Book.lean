import Template
import SingleFlip
import WordTape
import QuotientWalk

/-!
# A compactly addressed tape on every genuine witness-prefix query

Positions are not enumerated in order to read a page. The public address
of an ordinary slot is the candidate word itself. There are also m leading
blank slots, with unary addresses shorter than m, and one final port.
The blanks make it explicit that the start neighborhood is answer-free.
-/
namespace Book
open Complexity PNP LivePairs FixedTests Shutters Shutters.Node Calibration
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

def prior : WordTape.Order :=
  ⟨SingleFlip.Before,SingleFlip.before_irrefl,SingleFlip.before_swap,SingleFlip.before_trans⟩

def cap (q : Query) := q.1.length+1
def tape (q : Query) := WordTape.tape prior (cap q)
def width (q : Query) := cap q + (tape q).size

def hit (q : Query) (i : ℕ) :=
  if i < cap q then false else decide (Follow.Ext q ((tape q).word (i-cap q)))

def word (q : Query) (i : ℕ) :=
  if i < cap q then List.replicate i false else
  if i < width q then (tape q).word (i-cap q) else []

theorem account (q : Query) : width q ≤ 2^(cap q+2) := by
  have low := (tape q).bound
  have high : cap q + 1 < 2^(cap q + 1) := Nat.lt_two_pow_self
  rw [show cap q+2=cap q+1+1 by omega,Nat.pow_succ,width]
  omega

theorem lift {q : Query} {i : ℕ} (clear : cap q ≤ i) (lt : i < width q) :
    i-cap q < (tape q).size := by unfold width at lt; omega

theorem hit_iff {q : Query} {i : ℕ} (pos : i < width q) :
    hit q i = true ↔ cap q ≤ i ∧ Follow.Ext q (word q i) := by
  by_cases guard : i < cap q
  · simp [hit,guard,not_le.mpr guard]
  · simp [hit,word,guard,pos,le_of_not_gt guard]

theorem complete {q : Query} {w : Word} (h : Follow.Ext q w) :
    ∃ j < (tape q).size, (tape q).word j = w ∧ hit q (cap q+j) = true := by
  obtain ⟨j,lt,eq⟩ := (tape q).cover w (SAT.ThreeSAT.witness_length_le _ _ h.1)
  refine ⟨j,lt,eq,?_⟩
  rw [hit,ite_eq_right (by omega),Nat.add_sub_cancel_left,eq]
  exact decide_eq_true h

theorem semantics (q : Query) : live (width q) (hit q) ↔ yes q := by
  constructor
  · rintro ⟨i,hi,ok⟩
    exact ⟨_,((hit_iff hi).mp ok).2⟩
  · rintro ⟨w,hw⟩
    obtain ⟨j,lt,_,ok⟩ := complete (q:=q) (w:=w) hw
    exact ⟨cap q+j,Nat.add_lt_add_left lt _,ok⟩

abbrev Lawful (q : Query) (c : Ink) := Correct (width q) (hit q) c

theorem every (q : Query) : ∃ c, Lawful q c := Template.always _ _

theorem forced {q : Query} {c : Ink} (h : Lawful q c) :
    (opening c = true ↔ yes q) ∧ (ending c = true ↔ yes q) := by
  have e := h.forces.trans (semantics q)
  exact ⟨e,by rw [h.stops];exact e⟩

/-- Even an adversarial legal coloring, with no normalization, suffices.
Costs here count queries to the proposed coloring, not their evaluation. -/
theorem extract {q : Query} {c : Ink} (h : Lawful q c) (on : yes q) :
    let d := cap q + 2
    ∃ count ≤ d, ∃ i < width q,
      (Bisect.cached false 0 (width q) d).run (drift c) = (i,count) ∧
      Follow.Ext q (word q i) := by
  let d := cap q + 2
  obtain ⟨count,le,run⟩ := Bisect.cached_spec (drift c) 0 (width q) d
  rw [h.head] at run
  obtain ⟨lt,good⟩ := h.pinpoint d (account q) ((forced h).1.mpr on)
  exact ⟨count,le,_,lt,run,((hit_iff lt).mp good).2⟩

structure Page where
  q : Query
  node : Node
  valid : Good (width q) node

def startAt (q : Query) (u : Bool) : Page := ⟨q,start u,trivial⟩

def next (a : Bool) (p : Page) : Page :=
  ⟨p.q,Shutters.flip (width p.q) (hit p.q) a p.node,preserves _ _ p.valid⟩

theorem invol (a : Bool) (p : Page) : next a (next a p) = p := by
  cases p with
  | mk q x h =>
    have eq := twice (hit q) a h
    simp only [next,eq]

def machine : QuotientWalk.Machine Page where
  J := next
  inv := invol
  solo a p := Shutters.solo (width p.q) (hit p.q) a p.node
  shade a p := by
    have h := solo_flip (hit p.q) a p.valid
    exact fun e => (by decide : ∀ b : Bool, (!b) ≠ b) _ (h.symm.trans e)

/-- Only good nodes matter, so the value outside the physical graph is arbitrary. -/
def restrictTo (f : Page → Bool) (q : Query) : Ink := fun x =>
  if h : Good (width q) x then f ⟨q,x,h⟩ else false

theorem restrict_ok {f : Page → Bool} (h : ∀ p a, f (next a p) ≠ f p) (q : Query) :
    Lawful q (restrictTo f q) := by
  intro x good b
  unfold restrictTo
  rw [dite_eq_left good,dite_eq_left (preserves (hit q) b good)]
  exact (by decide : ∀ a c : Bool, a ≠ c → a = !c) _ _ (h ⟨q,x,good⟩ b)

theorem read_phase {f : Page → Bool} (h : ∀ p a, f (next a p) ≠ f p) (q : Query) :
    f (startAt q false) ≠ f (startAt q true) ↔ yes q := by
  have law := restrict_ok h q
  have e := law.start_pair.trans (semantics q)
  have a (u : Bool) : restrictTo f q (start u) = f (startAt q u) := by
    rw [restrictTo,dite_eq_left (show Good (width q) (start u) from trivial)]; rfl
  rw [a,a] at e
  exact e
end
end Book

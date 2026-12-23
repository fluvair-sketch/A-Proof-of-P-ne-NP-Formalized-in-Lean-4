import Book

/-! # Relative orientation without any demanded global coloring

A reader is balanced when both local moves give the same NEXT reading.
Equivalently it is constant on even orbits. We allow it to be useless on
arbitrarily many tapes. Distinguishing the starts on one tape supplies a
witness there; no claim that a negative report certifies nonexistence.
-/
namespace Invariant
open Shutters Shutters.Node Calibration PNP LivePairs Book
open scoped Classical

variable {N : ℕ} {test : ℕ → Bool} {f : Ink}

def Balanced (N : ℕ) (test : ℕ → Bool) (f : Ink) :=
  ∀ x, Good N x → f (Shutters.flip N test false x) = f (Shutters.flip N test true x)

def look (N : ℕ) (test : ℕ → Bool) (f : Ink) (i : ℕ) :=
  f (Shutters.flip N test false (port i false false)) ^^
  f (Shutters.flip N test false (port i true true))

theorem both {x} (h : Balanced N test f) (hx : Good N x) (b : Bool) :
    f (Shutters.flip N test false x) = f (Shutters.flip N test b x) := by
  cases b
  · rfl
  · exact h x hx

/-- One generator of the even translation group suffices. -/
theorem orbit : Balanced N test f ↔ ∀ x, Good N x →
    f (Shutters.flip N test true (Shutters.flip N test false x)) = f x := by
  constructor
  · intro h x hx
    rw [← h _ (preserves test false hx), twice test false hx]
  · intro h x hx
    have e := h _ (preserves test false hx)
    rw [twice test false hx] at e
    exact e.symm

theorem start_read (h : Balanced N test f) : look N test f 0 = opening f := by
  have l := both h (x:=port 0 false false) (by simp [Good]) true
  rw [look,l]
  simp [Shutters.flip,opening]

theorem stop_read (h : Balanced N test f) : look N test f N = false := by
  have r := both h (x:=port N true true) (by simp [Good]) true
  rw [look,r]
  simp [Shutters.flip]

theorem rigid (h : Balanced N test f) {i : ℕ} (lt : i<N) (miss : test i = false) (a u : Bool) :
    f (Shutters.flip N test false (port i a u)) = f (Shutters.flip N test false (port (i+1) a u)) := by
  rw [both h (x:=port i a u) (by simpa [Good] using lt.le) a,
    both h (x:=port (i+1) a u) (by simpa [Good] using lt) (!a)]
  cases a <;> simp [Shutters.flip,lt.ne,miss]

theorem genuine (h : Balanced N test f) {i : ℕ} (lt : i<N)
    (moved : look N test f i ≠ look N test f (i+1)) : test i = true := by
  cases m : test i
  · exact (moved (by rw [look,look,rigid h lt m,rigid h lt m])).elim
  · rfl

theorem recover (h : Balanced N test f) (diff : f (start false) ≠ f (start true))
    (d : ℕ) (enough : N ≤ 2^d) :
    ∃ cost ≤ d, ∃ j < N, (Bisect.cached true 0 N d).run (look N test f) = (j,cost) ∧
      test j = true := by
  have a : look N test f 0 = true := (start_read h).trans
    ((by decide : ∀ x y : Bool, x ≠ y → (x ^^ y) = true) _ _ diff)
  have e : look N test f 0 ≠ look N test f N := by rw [a,stop_read h];decide
  have lt : 0 < N := Nat.pos_of_ne_zero (fun z => e (by rw [z]))
  obtain ⟨count,le,run⟩ := Bisect.cached_spec (look N test f) 0 N d
  rw [a] at run
  obtain ⟨_,small,move⟩ := Bisect.finds _ 0 N d lt (by simpa using enough) e
  exact ⟨count,le,_,small,run,genuine h small move⟩

def Stable (F : Page → Bool) := ∀ p, F (Book.next false p) = F (Book.next true p)
def flags (F : Page → Bool) (q : Query) := F (startAt q false) ≠ F (startAt q true)

theorem two_steps (F : Page → Bool) : Stable F ↔
    ∀ p, F (Book.next true (Book.next false p)) = F p := by
  constructor
  · intro h p
    rw [← h,Book.invol]
  · intro h p
    have e := h (Book.next false p)
    rw [Book.invol] at e
    exact e.symm

theorem at_query {F : Page → Bool} (h : Stable F) (q : Query) :
    Balanced (width q) (Book.hit q) (restrictTo F q) := by
  intro x hx
  unfold restrictTo
  rw [dite_eq_left (preserves _ false hx),dite_eq_left (preserves _ true hx)]
  exact h ⟨q,x,hx⟩

theorem witness {F : Page → Bool} (h : Stable F) {q : Query} (eq : flags F q) :
    ∃ cost ≤ cap q+2, ∃ j < width q,
    (Bisect.cached true 0 (width q) (cap q+2)).run
      (look (width q) (Book.hit q) (restrictTo F q)) = (j,cost) ∧ Follow.Ext q (word q j) := by
  have st (b) : restrictTo F q (start b) = F (startAt q b) := by
    rw [restrictTo,dite_eq_left (show Good (width q) (start b) from trivial)];rfl
  obtain ⟨c,le,i,lt,e,a⟩ := recover (at_query h q) (by rw [st,st];exact eq) _ (account q)
  exact ⟨c,le,i,lt,e,((hit_iff lt).mp a).2⟩

theorem sound {F : Page → Bool} (h : Stable F) {q : Query} (e : flags F q) : yes q := by
  obtain ⟨_,_,_,_,_,a⟩ := witness h e
  exact ⟨_,a⟩

theorem of_flip {F : Page → Bool} (h : ∀ p a, F (Book.next a p) ≠ F p) : Stable F := by
  intro p
  exact (by decide : ∀ x y z : Bool, x ≠ z → y ≠ z → x=y) _ _ _ (h p false) (h p true)
end Invariant

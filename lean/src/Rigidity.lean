import Bridge

/-! # At least two breaks of physical continuity are needed

Every actual odd path changes its public tag, independently of its length.
This is stronger than merely excluding bounded words. There is nevertheless
no claim here that the tag tells a uniform decoder which way to orient the
many components with that same tag.
-/
namespace Rigidity
open Book Observation Routes Shutters Shutters.Node QuotientWalk Calibration
open scoped Classical
noncomputable section

/-- Cut immediately after a single successful position. -/
def region (j : ℕ) : Ink
  | start _ => false
  | stop _ => true
  | port i _ _ => Template.once j i
  | gap i _ _ => Template.once j (i+1)

theorem fixed {N j : ℕ} {h : ℕ → Bool} (lt : j<N) (on : h j = true)
    (x : Node) (hx : Good N x) (b : Bool) :
    region j (Shutters.flip N h b x) = region j x := by
  have no (i : ℕ) (e : h i = false) : Template.once j i = Template.once j (i+1) := by
    have ne : i ≠ j := fun g => Bool.false_ne_true (e.symm.trans (g.symm ▸ on))
    exact decide_eq_decide.mpr (by omega : j < i ↔ j < i+1)
  cases x with
  | start u => simp [Shutters.flip,region,Template.once]
  | stop u => simp [Shutters.flip,region,Template.once,lt]
  | port i a u =>
    by_cases e : b=a
    · by_cases last : i=N
      · subst i;simp [Shutters.flip,region,e,Template.once,lt]
      · cases m : h i
        · simp [Shutters.flip,region,e,last,m,no i m]
        · simp [Shutters.flip,region,e,last,m]
    · cases i <;> simp [Shutters.flip,e,region,Template.once]
  | gap i a u =>
    by_cases e : b=a
    · cases m : h i
      · simp [Shutters.flip,region,e,m,no i m]
      · simp [Shutters.flip,region,e,m]
    · simp [Shutters.flip,region,e]

variable {x y : Page} {w : List Bool}

theorem constant (p : Phys x w y) (v : Ink)
    (same : ∀ z, Good (width x.q) z → ∀ a, v (Shutters.flip (width x.q) (hit x.q) a z) = v z) :
    v x.node = v y.node := by
  induction p with
  | stay => rfl
  | step z a _ ih => exact (same z.node z.valid a).symm.trans (ih same)

theorem path_odd (p : Phys x w y) (c : Ink) (correct : Lawful x.q c) :
    c x.node ≠ c y.node ↔ w.length % 2 = 1 := by
  induction p with
  | stay => simp
  | step z a _ ih =>
    have o := ih correct
    have e : c (machine.J a z).node = !c z.node := correct z.node z.valid a
    simp only [id_eq] at o ⊢
    rw [e] at o
    have neg : ∀ a b : Bool, a ≠ b ↔ ¬ (!a) ≠ b := by decide
    rw [List.length_cons,neg,o];omega

def read (P : Bool) (t : Bool × Bool × Bool × Bool) (r : Bool) :=
  if t.1 then if t.2.1 then Template.value P r t.2.2.1 t.2.2.2
    else !Template.value P r t.2.2.1 t.2.2.2 else P && t.2.2.2

theorem marked (j : ℕ) (x : Node) : Template.paint true (Template.once j) x =
    read true (fields x) (region j x) := by cases x <;> rfl

theorem clear (x : Node) : Template.paint false (fun _ => false) x =
    read false (fields x) false := by cases x <;> rfl

theorem cannot_close (p : Phys x w y) (h : w.length % 2 = 1) : fields x.node ≠ fields y.node := by
  intro e
  by_cases liveQ : live (width x.q) (hit x.q)
  · obtain ⟨j,lt,on⟩ := liveQ
    have ne := (path_odd p _ (Template.one_switch lt on)).mpr h
    have stays := constant p (region j) (fixed lt on)
    exact ne (by rw [marked,marked,e,stays])
  · have ne := (path_odd p _ (Template.quiet liveQ)).mpr h
    exact ne (by rw [clear,clear,e])

/-- Even one identification of the two endpoints cannot close a single
physical odd walk, at ANY resolution retaining the public shape tag. -/
theorem no_one_break (k : ℕ) (p : Phys x w y) (odd : w.length%2=1) : panel k x ≠ panel k y :=
  fun e => cannot_close p odd (congrArg (fun a => a.1.1.1) e)
end
end Rigidity

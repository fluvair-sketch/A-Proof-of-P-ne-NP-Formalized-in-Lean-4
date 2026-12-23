import VPrice

/-! A diagram with m crossing choices. At each of the n input sites
one may switch any block of crossings in either direction and may also
leave constants. More generally, the control bit of each crossing may
itself have degree at most r. The degree bound multiplies by r. -/
namespace KnotRoundTrip.Next.Cube
variable {K : Type} [Field K] {n m r : ℕ} {d : ℤ} {f g : Reading K}

theorem replace (lo : Low n d f) (same : ∀ w : W, w.length=n → f w=g w) : Low n d g := by
  induction n generalizing d f g with
  | zero =>
    rw [Low] at lo ⊢
    rw [← same [] rfl];exact lo
  | succ n ih =>
    rw [Low] at lo ⊢
    have h (u : Bool) (w : W) (l : w.length=n) : f (u::w)=g (u::w) :=
      same _ (by rw [List.length_cons,l])
    exact ⟨fun u => ih (lo.1 u) (h u),ih lo.2 fun w l => congrArg₂ (· - ·) (h _ w l) (h _ w l)⟩

def flag (v : W) (j : ℕ) := (v[j]?).getD false
def Control (K : Type) [Field K] (n m r : ℕ) (s : W → W) :=
  (∀ w : W, w.length=n → (s w).length=m) ∧
  (∀ j : ℕ, j<m → Low n r (indicator K (fun w => flag (s w) j)))

theorem tail {s : W → W} (h : Control K n (m+1) r s) : Control K n m r (fun w => (s w).tail) := by
  constructor
  · intro w l
    rw [List.length_tail,h.1 w l];omega
  intro j u
  apply replace (h.2 (j+1) (by omega))
  intro w _
  change (if flag (s w) (j+1) then (1:K) else 0)=(if flag (s w).tail j then 1 else 0)
  cases s w <;> rfl

theorem compose {s : W → W} (h : Control K n m r s)
    (order : Low m d f) : Low n (d*r) (fun w => f (s w)) := by
  induction m generalizing d f s with
  | zero =>
    rw [Low] at order
    have e (w : W) (l : w.length=n) : s w=[] := List.length_eq_zero_iff.mp (h.1 w l)
    rcases order with pos|zero'
    · exact replace (increase (constant n (f [])) (mul_nonneg pos (by positivity)))
        (fun w l => by rw [e w l])
    exact replace (zero n _) (fun w l => by rw [e w l,zero'])
  | succ m ih =>
    rw [Low] at order
    have a := ih (tail h) (order.1 false)
    have b := multiply (h.2 0 (by omega)) (ih (tail h) order.2)
    rw [show (r:ℤ)+(d-1)*r=d*r by ring] at b
    apply replace (add a b)
    intro w l
    have size := h.1 w l
    cases e : s w with
    | nil => rw [e] at size;cases size
    | cons v u =>
      cases v <;> simp [atBit,delta,indicator,flag,e]

theorem dependent (K : Type) [Field K] (n : ℕ) (i : ℕ) (b : Bool → Bool) :
    Low n 1 (indicator K (fun w => b (flag w i))) := by
  induction n generalizing i with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rw [Low]
    cases i with
    | zero =>
      let z := fun c => if b c then (1:K) else 0
      exact ⟨fun c => increase (constant n (z c)) (by decide),
        increase (constant n (z true-z false)) (by decide)⟩
    | succ i =>
      exact ⟨fun _ => ih i,replace (zero n _) fun w _ =>
        (sub_self (indicator K (fun w => b (flag w i)) w)).symm⟩

/-- The same input bit may be repeated arbitrarily often, with either sign. -/
theorem groups (K : Type) [Field K] {s : W → W}
    (size : ∀ w : W, w.length=n → (s w).length=m)
    (locality : ∀ j<m, ∃ (i : ℕ) (b : Bool → Bool),
      ∀ w : W, w.length=n → flag (s w) j=b (flag w i)) :
    Control K n m 1 s := by
  refine ⟨size,fun j h => ?_⟩
  obtain ⟨i,b,e⟩ := locality j h
  apply replace (dependent K n i b)
  intro w l
  simp [indicator,e w l]

end KnotRoundTrip.Next.Cube

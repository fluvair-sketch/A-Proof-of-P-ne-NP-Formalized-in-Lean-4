import AskGate
import IndependentGates

/-! Put the local counterexamples in the execution order of ONE network.
No hypothesis assumes that the gates are already independent. -/
namespace GateSelf
namespace Net
variable {n k o : ℕ}

def signal : {n : ℕ} → Net o n → ℕ → Vec n → F
  | _, .done _, _, _ => 0
  | _, .gate l r _, 0, x => Wire.eval l x * Wire.eval r x
  | _, .gate l r more, i+1, x => more.signal i (push (Wire.eval l x * Wire.eval r x) x)

theorem at_site (p : Head n k) (l r : Wire k) (C : Net o (k+1)) (x : Vec n) :
    (p.plug (.gate l r C)).signal p.len x = Wire.eval l (p.run x) * Wire.eval r (p.run x) := by
  induction p with
  | stop => rfl
  | more _ _ _ ih => simp only [Head.plug,Head.len,signal,Head.run,ih]
end Net
namespace Head
variable {n k o : ℕ}

theorem keeps (p : Head n k) (i : Fin n) : ∃ j : Fin k, ∀ x, p.run x j = x i := by
  induction p with
  | stop => exact ⟨i,fun _ => rfl⟩
  | more l r rest ih =>
    obtain ⟨j,hj⟩ := ih i.succ
    refine ⟨j, fun x => ?_⟩
    rw [run,hj,push_succ]

theorem prior_gate (p : Head n k) (C : Net o k) (i : ℕ) (hi : i < p.len) :
    ∃ j : Fin k, ∀ x, p.run x j = (p.plug C).signal i x := by
  induction p generalizing i with
  | stop => simp [len] at hi
  | more l r rest ih =>
    cases i with
    | zero =>
      obtain ⟨j,hj⟩ := rest.keeps 0
      refine ⟨j, fun x => ?_⟩
      rw [run,hj,push_zero]; rfl
    | succ i =>
      obtain ⟨j,hj⟩ := ih C i (by simpa [len] using hi)
      refine ⟨j, fun x => ?_⟩
      rw [run,hj];rfl
end Head

namespace Net
variable {n o : ℕ} {R : Vec n → Vec o → Prop} {C : Net o n}

/-- Realized critical subsets and a triangular test in the same statement. -/
structure Frame (R : Vec n → Vec o → Prop) (C : Net o n) where
  rows : Fin C.cost → Finset (Vec n)
  size : ∀ i, (rows i).card ≤ n + i.val + 2
  sensitivity : ∀ i, ∃ k, ∃ s : Site n o k, s.original = C ∧ s.pre.len = i.val ∧
    (∀ x ∈ rows i, s.Critical R x)
  odd : ∀ i, ∑ x ∈ rows i, C.signal i.val x = 1
  earlier : ∀ i j, j < i → ∑ x ∈ rows i, C.signal j.val x = 0
  affine : ∀ i (a : Wire n), ∑ x ∈ rows i, Wire.eval a x = 0

private theorem one_row (h : Minimum R C) (i : ℕ) (hi : i < C.cost) :
    ∃ S : Finset (Vec n), S.card ≤ n+i+2 ∧
      (∃ k, ∃ s : Site n o k, s.original = C ∧ s.pre.len = i ∧ (∀ x ∈ S, s.Critical R x)) ∧
      (∑ x ∈ S, C.signal i x) = 1 ∧
      (∀ j, j < i → ∑ x ∈ S, C.signal j x = 0) ∧
      ∀ a : Wire n, ∑ x ∈ S, Wire.eval a x = 0 := by
  obtain ⟨k,s,rfl,rfl,S,_,sz,hc⟩ := Site.all_minimum R C h i hi
  refine ⟨S,sz,⟨k,s,rfl,rfl,hc.1⟩,?_,?_,?_⟩
  · simp only [Site.original,at_site]
    exact hc.2.2
  · intro j hj
    obtain ⟨t,ht⟩ := s.pre.prior_gate (.gate s.l s.r s.post) j hj
    have eq : (fun x => s.original.signal j x) = s.prior t.succ := by
      funext x
      rw [Site.prior,push_succ,ht];rfl
    exact (congrArg (fun f => ∑ x ∈ S, f x) eq).trans (hc.2.1 t.succ)
  · intro a
    unfold Wire.eval
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    have hz : (∑ x ∈ S, push 1 x j) = 0 := by
      cases j using Fin.cases with
      | zero => simpa only [Site.prior,push_zero] using hc.2.1 0
      | succ j =>
        obtain ⟨t,ht⟩ := s.pre.keeps j
        simpa only [Site.prior,push_succ,ht] using hc.2.1 t.succ
    rw [hz,mul_zero]

theorem minimum_frame (h : Minimum R C) : Nonempty (Frame R C) := by
  choose S sz crit diag below affine using fun i : Fin C.cost => one_row h i.val i.isLt
  exact ⟨⟨S,sz,crit,diag,fun i j hji => below i j.val hji,affine⟩⟩

namespace Frame
variable (u : Frame R C)
noncomputable def t (i : Fin C.cost) (x : Vec n) : F := if x ∈ u.rows i then 1 else 0

theorem apply_test (i : Fin C.cost) (f : Vec n → F) :
    ∑ x, u.t i x * f x = ∑ x ∈ u.rows i, f x := by
  simp [t,ite_mul]

include u in
/-- In particular one may select any 34 distinct gates in increasing order.
The generators in this theorem must generate the measured functions, not
merely compute an equal output. -/
theorem no_compression {m k : ℕ} (p : Fin m → Fin C.cost) (ord : StrictMono p)
    (w : Fin k → Vec n → F) (a : Fin m → Fin k → F) (b : Fin m → Wire n)
    (gen : ∀ i x, C.signal (p i).val x = Wire.eval (b i) x + ∑ j, a i j * w j x) :
    m ≤ k := by
  refine IndependentGates.lowerBound (fun i => C.signal (p i).val) (fun i => u.t (p i))
    (fun i => ?_) (fun i j hj => ?_) w a (fun i x => Wire.eval (b i) x) (fun i j => ?_) gen
  · rw [apply_test]; exact u.odd (p i)
  · rw [apply_test]; exact u.earlier (p i) (p j) (ord hj)
  · rw [apply_test]; exact u.affine (p i) (b j)
end Frame
end Net
end GateSelf

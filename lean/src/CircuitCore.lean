import AuditReplay

/-!
# Ordered XOR-AND circuits and actual gate surgery

The current register vector contains the primary bits and all earlier ANDs.
An affine wire is literally a vector of coefficients, including the constant.
A continuation may use a register as many times as it likes. Removing a gate
rewrites the inputs of the entire continuation, rather than truncating a trace.
-/
namespace GateSelf
abbrev F := ZMod 2
abbrev Vec (n : ℕ) := Fin n → F
abbrev Wire (n : ℕ) := Vec (n+1)

def push {n : ℕ} (b : F) (x : Vec n) : Vec (n+1) := Fin.cons b x
@[simp] theorem push_zero {n : ℕ} (b : F) (x : Vec n) : push b x 0 = b := rfl
@[simp] theorem push_succ {n : ℕ} (b : F) (x : Vec n) (i : Fin n) :
    push b x i.succ = x i := by simp [push]

namespace Wire
variable {n k : ℕ}

def eval (a : Wire n) (x : Vec n) : F := ∑ j, a j * push 1 x j

def unit (i : Fin (n+1)) : Wire n := Pi.single i 1

@[simp] theorem eval_unit (i : Fin (n+1)) (x : Vec n) : eval (unit i) x = push 1 x i := by
  simp [eval,unit,Pi.single_apply]

def withOne (p : Fin n → Wire k) : Fin (n+1) → Wire k := Fin.cons (unit 0) p

def subst (a : Wire n) (p : Fin n → Wire k) : Wire k :=
  fun j => ∑ i, a i * withOne p i j

theorem withOne_eval (p : Fin n → Wire k) (x : Vec k) (i : Fin (n+1)) :
    eval (withOne p i) x = push 1 (fun j => eval (p j) x) i := by
  cases i using Fin.cases with
  | zero => simp [withOne]
  | succ i => simp [withOne]

theorem eval_subst (a : Wire n) (p : Fin n → Wire k) (x : Vec k) :
    eval (subst a p) x = eval a (fun i => eval (p i) x) := by
  calc
    _ = ∑ i, a i * eval (withOne p i) x := by
      simp only [eval,subst,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp only [withOne_eval]; rfl

def shift (a : Wire n) : Wire (n+1) := subst a (fun i => unit i.succ.succ)

@[simp] theorem eval_shift (a : Wire n) (b : F) (x : Vec n) :
    eval (shift a) (push b x) = eval a x := by
  simp [shift,eval_subst]

def after (p : Fin n → Wire k) : Fin (n+1) → Wire (k+1) :=
  Fin.cons (unit (0 : Fin (k+1)).succ) (fun i => shift (p i))

theorem after_eval (p : Fin n → Wire k) (b : F) (x : Vec k) :
    (fun i => eval (after p i) (push b x)) = push b (fun i => eval (p i) x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change eval (unit (0 : Fin (k+1)).succ) (push b x) = b
    rw [eval_unit, push_succ,push_zero]
  | succ j => simp [after]

def splice (a : Wire n) : Fin (n+1) → Wire n := Fin.cons a (fun i => unit i.succ)

theorem splice_eval (a : Wire n) (x : Vec n) :
    (fun i => eval (splice a i) x) = push (eval a x) x := by
  funext i
  cases i using Fin.cases <;> simp [splice]
end Wire

/-- `Net o n` consumes n available registers and produces o bits. -/
inductive Net (o : ℕ) : ℕ → Type where
  | done {n : ℕ} (out : Fin o → Wire n) : Net o n
  | gate {n : ℕ} (l r : Wire n) (tail : Net o (n+1)) : Net o n

namespace Net
variable {n k o : ℕ}

def cost : {n : ℕ} → Net o n → ℕ
  | _, .done _ => 0
  | _, .gate _ _ more => more.cost + 1

def run : {n : ℕ} → Net o n → Vec n → Vec o
  | _, .done out, x => fun i => Wire.eval (out i) x
  | _, .gate l r more, x => more.run (push (Wire.eval l x * Wire.eval r x) x)

def rewire : {n k : ℕ} → Net o n → (Fin n → Wire k) → Net o k
  | _, _, .done out, p => .done (fun i => Wire.subst (out i) p)
  | _, _, .gate l r more, p =>
      .gate (Wire.subst l p) (Wire.subst r p) (more.rewire (Wire.after p))

@[simp] theorem cost_rewire (C : Net o n) (p : Fin n → Wire k) :
    (C.rewire p).cost = C.cost := by
  induction C generalizing k with
  | done => rfl
  | gate _ _ _ ih => simp only [rewire,cost,ih]

theorem run_rewire (C : Net o n) (p : Fin n → Wire k) (x : Vec k) :
    (C.rewire p).run x = C.run (fun i => Wire.eval (p i) x) := by
  induction C generalizing k with
  | done => funext i; exact Wire.eval_subst _ p x
  | gate l r more ih => simp only [rewire,run,ih,Wire.after_eval,Wire.eval_subst]

/-- Correctness on solvable inputs; ties may be resolved differently. -/
def Solves (R : Vec n → Vec o → Prop) (C : Net o n) : Prop :=
  ∀ x w, R x w → R x (C.run x)

def Minimum (R : Vec n → Vec o → Prop) (C : Net o n) : Prop :=
  Solves R C ∧ ∀ D : Net o n, Solves R D → C.cost ≤ D.cost
end Net

/-- Upstream DAG fragment, stopping immediately before the tested gate. -/
inductive Head : ℕ → ℕ → Type where
  | stop {n : ℕ} : Head n n
  | more {n k : ℕ} (l r : Wire n) (rest : Head (n+1) k) : Head n k

namespace Head
variable {n k o : ℕ}
def len : {n k : ℕ} → Head n k → ℕ
  | _, _, .stop => 0
  | _, _, .more _ _ rest => rest.len + 1

def run : {n k : ℕ} → Head n k → Vec n → Vec k
  | _, _, .stop, x => x
  | _, _, .more l r rest, x => rest.run (push (Wire.eval l x * Wire.eval r x) x)

def plug : {n k : ℕ} → Head n k → Net o k → Net o n
  | _, _, .stop, C => C
  | _, _, .more l r rest, C => .gate l r (rest.plug C)

theorem registers (h : Head n k) : k = n + h.len := by
  induction h with
  | stop => simp [len]
  | more l r rest ih => simp only [len]; omega

@[simp] theorem cost_plug (h : Head n k) (C : Net o k) : (h.plug C).cost = h.len + C.cost := by
  induction h with
  | stop => simp [plug,len]
  | more l r rest ih => simp only [plug,len,Net.cost,ih]; omega

theorem run_plug (h : Head n k) (C : Net o k) (x : Vec n) : (h.plug C).run x = C.run (h.run x) := by
  induction h with
  | stop => rfl
  | more l r rest ih => simp only [plug,run,Net.run,ih]
end Head

structure Site (n o k : ℕ) where
  pre : Head n k
  l : Wire k
  r : Wire k
  post : Net o (k+1)

namespace Site
variable {n k o : ℕ}
def original (s : Site n o k) := s.pre.plug (.gate s.l s.r s.post)
def bypass (s : Site n o k) (a : Wire k) := s.pre.plug (s.post.rewire (Wire.splice a))
def prior (s : Site n o k) (j : Fin (k+1)) (x : Vec n) := push 1 (s.pre.run x) j
def product (s : Site n o k) (x : Vec n) :=
  Wire.eval s.l (s.pre.run x) * Wire.eval s.r (s.pre.run x)
def resumeWith (s : Site n o k) (x : Vec n) (b : F) := s.post.run (push b (s.pre.run x))
def flipped (s : Site n o k) (x : Vec n) := s.resumeWith x (1 - s.product x)

theorem cost_bypass (s : Site n o k) (a : Wire k) :
    (s.bypass a).cost + 1 = s.original.cost := by
  simp only [bypass,original,Head.cost_plug,Net.cost,Net.cost_rewire];omega

theorem run_original (s : Site n o k) (x : Vec n) :
    s.original.run x = s.resumeWith x (s.product x) := by
  rw [original,Head.run_plug];rfl

theorem run_bypass (s : Site n o k) (a : Wire k) (x : Vec n) :
    (s.bypass a).run x = s.resumeWith x (Wire.eval a (s.pre.run x)) := by
  rw [bypass,Head.run_plug,Net.run_rewire,Wire.splice_eval];rfl

/-- The intervention is available at every topological position, not just the last. -/
theorem locate (C : Net o n) (i : ℕ) (hi : i < C.cost) :
    ∃ k, ∃ s : Site n o k, s.original = C ∧ s.pre.len = i := by
  induction C generalizing i with
  | done => simp [Net.cost] at hi
  | @gate j l r tail ih =>
    cases i with
    | zero => exact ⟨j, ⟨.stop,l,r,tail⟩,rfl,rfl⟩
    | succ i =>
      obtain ⟨k,s,he,hl⟩ := ih i (by simpa [Net.cost] using hi)
      exact ⟨k,⟨.more l r s.pre,s.l,s.r,s.post⟩,congrArg (Net.gate l r) he,congrArg Nat.succ hl⟩
end Site
end GateSelf

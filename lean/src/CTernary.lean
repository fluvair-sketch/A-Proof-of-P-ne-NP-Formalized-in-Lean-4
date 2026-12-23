import CPair

/-! For any positive clock degree and every common initializer,
the compensated pair is invisible to all ternary left racks and all
affine tables. The short proof uses stride three and the last two
positions; no enormous evaluation of the high-degree cones. -/
namespace KnotRoundTrip.Next.Ternary
open PNP.TriangleSimulation
open scoped Classical

abbrev Q := Fin 3
abbrev Op := Q → Q → Q
abbrev Line := ℤ → Q

def step (f : Op) (x : Line) (j : ℤ) := f (x j) (x (j+1))
def run (f : Op) (x : Line) : ℕ → Line
  | 0 => x
  | n+1 => step f (run f x n)

theorem add (f : Op) (x : Line) (s t : ℕ) : run f x (s+t)=run f (run f x s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc,run,ih];rfl

theorem shift (f : Op) (x : Line) (n : ℕ) (j : ℤ) :
    merge f (window (n+1) x j) = window n (step f x) j := by
  funext i
  change f (x (j+i.val)) (x (j+↑(i.val+1:ℕ)))=_
  rw [show j+↑(i.val+1:ℕ)=j+i.val+1 by omega]
  rfl

theorem cleanup (f : Op) (x : Line) (n t : ℕ) (j : ℤ) :
    shrink f n t (window (n+t) x j)=window n (run f x t) j := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change shrink f n t (merge f (window (n+t+1) x j))=_
    rw [shift,ih,show t+1=1+t by omega,add];rfl

theorem apex_run (f : Op) (x : Line) (r : ℕ) :
    apex f r x=run f x (2*r) (-(r:ℤ)) := by rw [apex,cleanup];simp [window]

def block (f : Op) (a b c d : Q) := f (f (f a b) (f b c)) (f (f b c) (f c d))
def Stride (f : Op) := ∀ a b c d, block f a b c d=block f a 0 0 d
def affine (a b c : Q) : Op := fun x y => a*x+b*y+c

set_option maxHeartbeats 2000000 in
theorem shuffle : ∀ a b c, Stride (affine a b c) := by
  unfold Stride
  decide +kernel

theorem block3 {f : Op} (good : Stride f) (x : Line) (n : ℕ) (j : ℤ) :
    run f x (n+3) j=block f (run f x n j) 0 0 (run f x n (j+3)) := by
  rw [← good (run f x n j) (run f x n (j+1)) (run f x n (j+2)) (run f x n (j+3))]
  simp only [run,step,block,add_assoc]
  rfl

theorem invisible {f : Op} (good : Stride f) (x y : Line)
    (eq : ∀ j : ℤ, j%3=0 → x j=y j) (n : ℕ) (j : ℤ) (res : j%3=0) :
    run f x (3*n) j=run f y (3*n) j := by
  induction n generalizing j with
  | zero => exact eq j res
  | succ n ih =>
    rw [Nat.mul_succ,block3 good,block3 good,ih j res,ih (j+3) (by omega)]

def Forget (f : Op) := ∀ a b c, f (f a b) c=f b c

theorem drift {f : Op} (h : Forget f) (x : Line) (n : ℕ) (j : ℤ) (b : Q) :
    f (run f x n j) b=f (x (j+n)) b := by
  induction n generalizing j with
  | zero => simp [run]
  | succ n ih =>
    rw [run,step,h,ih,show j+1+↑n=j+↑(n+1:ℕ) by omega]

theorem tail {f : Op} (h : Forget f) (x y : Line) (n : ℕ) (j : ℤ)
    (a : x (j+n-1)=y (j+n-1)) (b : x (j+n)=y (j+n)) :
    run f x n j=run f y n j := by
  induction n generalizing j with
  | zero => exact by simpa [run] using b
  | succ n ih =>
    rw [run,run,step,step,drift h,drift h]
    rw [show j+↑(n+1:ℕ)-1=j+↑n by omega] at a
    rw [a,ih (j+1) (by rwa [show j+1+↑n-1=j+↑n by omega])
      (by rwa [show j+1+↑n=j+↑(n+1:ℕ) by omega])]

def LeftRack (f : Op) :=
  (∀ i j k, f i j=f i k → j=k) ∧ ∀ i j k, f i (f j k)=f (f i j) (f i k)

def permutation (i : Fin 6) (x : Q) : Q :=
  let v : Q := ⟨i.val%3, Nat.mod_lt _ (by decide)⟩
  if i.val<3 then v+x else v-x

theorem enumerates (r : Q → Q) (inj : Function.Injective r) :
    ∃ i, r=permutation i := by
  have tab : ∀ a b c : Q, a≠b → a≠c → b≠c →
      ∃ i, permutation i 0=a ∧ permutation i 1=b ∧ permutation i 2=c := by decide +kernel
  obtain ⟨i,a,b,c⟩ := tab (r 0) (r 1) (r 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  refine ⟨i,funext fun j => ?_⟩
  fin_cases j
  · exact a.symm
  · exact b.symm
  · exact c.symm

def table (i j k : Fin 6) : Op :=
  fun a => permutation (if a=0 then i else if a=1 then j else k)

set_option maxHeartbeats 3000000 in
theorem classify {f : Op} (h : LeftRack f) :
    Forget f ∨ f=affine 2 2 0 := by
  have enum : ∀ i j k : Fin 6,
      (∀ a b c, table i j k a (table i j k b c)=table i j k (table i j k a b) (table i j k a c)) →
      (∀ a b c, table i j k (table i j k a b) c=table i j k b c) ∨
      (∀ a b, table i j k a b=affine 2 2 0 a b) := by decide +kernel
  have perm (a) := enumerates (f a) (fun {_ _} => h.1 a _ _)
  obtain ⟨i,a⟩ := perm 0
  obtain ⟨j,b⟩ := perm 1
  obtain ⟨k,c⟩ := perm 2
  have e : f=table i j k := by
    funext t
    fin_cases t
    · exact a
    · exact b
    · exact c
  subst f
  exact (enum i j k h.2).imp_right fun z => funext fun u => funext (z u)

theorem main {s : Word} (hs : s.length=5) (t : BinaryTable 3)
    (d : ℕ) (hd : 0 < d) (h : Stride t.op ∨ LeftRack t.op ∨ Forget t.op) :
    (Probe.mk d 3 t).answer (Pair.word false s)=(Probe.mk d 3 t).answer (Pair.word true s) := by
  let r := 42^d
  have le : 42≤r := by simpa [r] using Nat.pow_le_pow_right (show 0<42 by decide) hd
  have multiple : 3∣r := by
    cases d with
    | zero => omega
    | succ d =>
      unfold r
      rw [pow_succ]
      exact dvd_mul_of_dvd_right (by decide : 3∣42) _
  have size (b) : radius d (Pair.word b s)=r := by rw [radius,Pair.aperture hs]
  let x := fun b => initial t.seed (Pair.word b s)
  simp only [Probe.answer,size,apex_run]
  apply congrArg Fin.val
  have agree (j : ℤ) (a : j≠31) (b : j≠35) :
      x false j=x true j := congrArg t.seed (Pair.overlap s j a b)
  have split : Stride t.op ∨ Forget t.op := by
    rcases h with u|z|u
    · exact Or.inl u
    · rcases classify z with u|e
      · exact Or.inr u
      · rw [e];exact Or.inl (shuffle _ _ _)
    · exact Or.inr u
  change run t.op (x false) (2*r) (-(r:ℤ))=run t.op (x true) (2*r) (-(r:ℤ))
  rcases split with u|u
  · have eq (j : ℤ) (z : j%3=0) := agree j (by omega) (by omega)
    obtain ⟨a,e⟩ := multiple
    rw [show 2*r=3*(2*a) by omega]
    exact invisible u _ _ eq _ _ (by omega)
  · exact tail u _ _ _ _ (agree _ (by omega) (by omega)) (agree _ (by omega) (by omega))

end KnotRoundTrip.Next.Ternary

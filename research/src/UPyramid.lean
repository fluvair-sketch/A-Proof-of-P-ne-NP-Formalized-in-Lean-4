import UNet
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! One finite universe of named wires for the entire triangle.
There is no second oracle for the upper rows. All their bits are
initially false and are restored by a reversed list of gates. -/
namespace KnotRoundTrip.Next.Universal.Pyramid
open PNP.TriangleSimulation
open Net (State Gate)
open Layer (Index Tile Pulse)
open scoped Classical
noncomputable section

abbrev Bank (m n : ℕ) := Nat.rec (motive:=fun _ => Type) (Index m 1)
  (fun j T => Index m (1+(j+1)) ⊕ T) n

@[instance_reducible] def bankFinite (m : ℕ) : (n : ℕ) → Fintype (Bank m n)
  | 0 => inferInstanceAs (Fintype (Index m 1))
  | n+1 =>
    letI := bankFinite m n
    inferInstanceAs (Fintype (Index m (1+(n+1)) ⊕ Bank m n))
attribute [instance] bankFinite

variable {m n : ℕ}

def front (m : ℕ) : (n : ℕ) → Index m (1+n) → Bank m n
  | 0 => id
  | _+1 => Sum.inl

def tip (m : ℕ) : (n : ℕ) → Fin m → Bank m n
  | 0,i => (0,i)
  | n+1,i => .inr (tip m n i)

def load : (n : ℕ) → Tile m (1+n) → State (Bank m n)
  | 0,s => s
  | _+1,s => Sum.elim s (fun _ => false)

theorem blank (m n : ℕ) : load n (Layer.blank m _)=(fun _ => false) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (Sum.elim (Layer.blank m (1+(n+1))) (fun _ : Bank m n => false))=_
    funext i;cases i <;> rfl

theorem inject (m n : ℕ) : Function.Injective (front m n) := by
  cases n
  · exact Function.injective_id
  exact Sum.inl_injective

theorem push (s : Tile m (1+n)) (k : Index m (1+n)) (b : Bool) (i : Bank m n) :
    load n (fun j => if j=k then s j ^^ b else s j) i=
      if i=front m n k then load n s i ^^ b else load n s i := by
  cases n with
  | zero =>
    change Index m 1 at i
    change Index m 1 at k
    by_cases e : i=k <;> simp [e,front,load]
  | succ n =>
    change Index m (1+(n+1)) ⊕ Bank m n at i
    cases i with
    | inl j => simp [load,front]
    | inr j => simp [load,front]

variable (op : Fin m → Fin m → Fin m)

def emit (q : Pulse m (1+n)) : Gate (Bank m (n+1)) :=
  ⟨Sum.inl (Layer.U q),Sum.inl (Layer.V q),Sum.inr (front m n (Layer.target op q)),
    (by intro e;cases e),(by intro e;cases e)⟩

theorem fire (s : Tile m (1+(n+1))) (t : Tile m (1+n)) (q : Pulse m (1+n)) :
    Net.turn (emit op q) (Sum.elim s (load n t)) =
      Sum.elim s (load n (Layer.fire op s q t)) := by
  funext i
  change Index m (1+(n+1)) ⊕ Bank m n at i
  cases i with
  | inl u => simp [Net.turn,emit]
  | inr i =>
    have e := push t (Layer.target op q) (s (Layer.U q) && s (Layer.V q)) i
    unfold Layer.fire
    simpa [Net.turn,emit] using e.symm

theorem stage (s : Tile m (1+(n+1))) (t : Tile m (1+n)) (L : List (Pulse m (1+n))) :
    Net.run (L.map (emit op)) (Sum.elim s (load n t)) =
      Sum.elim s (load n (Layer.run op s L t)) := by
  induction L with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons,Net.cons,ih,fire]
    rfl

def rise : (n : ℕ) → List (Gate (Bank m n))
  | 0 => []
  | n+1 => (rise n).map (Net.send (Sum.inr : Bank m n → Bank m (n+1)) Sum.inr_injective) ++
      (Layer.program m (1+n)).map (emit op)

theorem built (n : ℕ) (w : Row (Fin m) (1+n)) (a : Fin m) :
    Net.run (rise op n) (load n (Layer.paint w)) (tip m n a) =
      decide (shrink op 1 n w 0=a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := Layer.paint w
    have u := stage op s (Layer.blank m _) (Layer.program m (1+n))
    rw [blank,Layer.computes] at u
    have t := Net.project (Sum.inr : Bank m n → Index m (1+(n+1)) ⊕ Bank m n)
      Sum.inr_injective (rise op n) (Sum.elim s (load n (Layer.paint (merge op w))))
    rw [rise,Net.cat,load]
    refine Eq.trans (congrArg (fun row => Net.run ((rise op n).map
      (Net.send (Sum.inr : Bank m n → Index m (1+(n+1)) ⊕ Bank m n) Sum.inr_injective))
      row (Sum.inr (tip m n a))) u) ?_
    exact (congrFun t (tip m n a)).trans (ih (merge op w))

def program (n : ℕ) : List (Gate (Net.output (Bank m n))) :=
  if h : 1<m then Net.clean (rise op n) (tip m n ⟨1,h⟩) else []

theorem correct (n : ℕ) (w : Row (Fin m) (1+n)) (z : Bool) :
    let s := load n (Layer.paint w)
    Net.run (program op n) (Net.pad s z)=
      Net.pad s (z ^^ decide ((shrink op 1 n w 0).val=1)) := by
  by_cases h : 1<m
  · dsimp only
    rw [program,dite_eq_left h,Net.cleaned,built]
    simp [Fin.ext_iff]
  · have e : (shrink op 1 n w 0).val≠1 := by omega
    simp only [program,dite_eq_right h,decide_eq_false e,Bool.xor_false]
    rfl

theorem riseSize (n : ℕ) : 2*(rise op n).length=n*(n+1)*(m*m) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,List.length_append,List.length_map,List.length_map,Layer.volume,mul_add,ih]
    ring

theorem size (n : ℕ) : (program op n).length≤n*(n+1)*(m*m)+1 := by
  unfold program
  split
  · rw [Net.length,riseSize]
  exact Nat.zero_le _

theorem width (m n : ℕ) : Fintype.card (Bank m n)=Machine.wires m n := by
  induction n with
  | zero => simp [Bank,Index,Machine.wires]
  | succ n ih =>
    change Fintype.card (Index m (1+(n+1)) ⊕ Bank m n)=_
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ih,Machine.wires]

end
end KnotRoundTrip.Next.Universal.Pyramid

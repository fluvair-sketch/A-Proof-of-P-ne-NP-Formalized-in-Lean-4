import Cone

/-! Odd radii. The open end of an even query becomes odd after a
literal bit is appended. A two-letter operation in the Skip case is
still blind to two of the four odd residues. -/
namespace KnotRoundTrip.Next.Binary
open BinaryLaws Cone PNP.TriangleSimulation

variable {op : Bin}

set_option maxHeartbeats 1500000 in
theorem contract (h : Skip op) (a b c : Fin 2) :
    g op (g op a 0 b) 0 (g op b 0 c)=g op a 0 c := by
  let table (p q r s : Fin 2) : Bin := fun u v =>
    if u=0 then (if v=0 then p else q) else (if v=0 then r else s)
  have repr : op=table (op 0 0) (op 0 1) (op 1 0) (op 1 1) := by
    have cases2 : ∀ x : Fin 2, x=0 ∨ x=1 := by decide
    funext i j
    rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> rfl
  have law : ∀ p q r s : Fin 2, let f := table p q r s
        Skip f → ∀ x y z : Fin 2, g f (g f x 0 y) 0 (g f y 0 z)=g f x 0 z := by
    simp only [table,Skip]
    decide +kernel
  rw [repr] at h ⊢
  exact law _ _ _ _ h a b c

private theorem two (x : Line) (t : Nat) (i : Int) :
    run op x (t+2) i = g op (run op x t i) (run op x t (i+1)) (run op x t (i+2)) := by
  simp only [run,Cone.next,g,Int.add_assoc];rfl

theorem skip2 (h : Skip op) (x : Line) (t : Nat) (i : Int) :
    run op x (t+2) i=g op (run op x t i) 0 (run op x t (i+2)) := by
  rw [two];exact h _ _ _ _

theorem skip4 (h : Skip op) (x : Line) (t : Nat) (i : Int) :
    run op x (t+4) i=g op (run op x t i) 0 (run op x t (i+4)) := by
  rw [skip2 h x (t+2),skip2 h x t,skip2 h x t,contract h,show i+2+2=i+4 by omega]

theorem skip8 (h : Skip op) (x : Line) (t : Nat) (i : Int) :
    run op x (t+8) i=g op (run op x t i) 0 (run op x t (i+8)) := by
  rw [skip4 h x (t+4),skip4 h x t,skip4 h x t,contract h,show i+4+4=i+8 by omega]

theorem along (h : Skip op) (x y : Line) (t : Nat) (i : Int)
    (e : ∀ j : Int, j%8=i%8 → x j=y j) : run op x (8*t) i=run op y (8*t) i := by
  induction t generalizing i with
  | zero => exact e _ rfl
  | succ t ih =>
    rw [Nat.mul_succ,skip8 h,skip8 h,ih i e,ih (i+8) (fun j hj => e j (by omega))]

theorem residue (h : Skip op) (x y : Line) (r : Nat) (hr : r%8=1)
    (e : ∀ j : Int, j%8=7 ∨ j%8=1 → x j=y j) :
    apex op r x=apex op r y := by
  rw [apex_eq,apex_eq,show 2*r=8*(r/4)+2 by omega,skip2 h,skip2 h,
    along h x y _ (-(r:Int)) (fun j hj => e j (.inl (by omega))),
    along h x y _ (-(r:Int)+2) (fun j hj => e j (.inr (by omega)))]

private theorem left (h : Left op) (x : Line) (n : Nat) (i : Int) :
    run op x (n+1) i = op (x i) (x (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [two,h];exact ih

private theorem right (h : Right op) (x : Line) (n : Nat) (i : Int) :
    run op x (n+1) i=op (x (i+n)) (x (i+n+1)) := by
  induction n generalizing i with
  | zero => simp [run,Cone.next]
  | succ n ih =>
    rw [two,h]
    have e := ih (i+1)
    rw [show i+1+n=i+(↑(n+1:Nat) : Int) by omega] at e
    rw [run,Cone.next,show i+1+1=i+2 by omega] at e
    exact e

private theorem stable (h : Stable op) (x : Line) (n : Nat) (i : Int) :
    run op x (2*(n+1)) i=run op x 2 (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have u (t : Nat) : run op x (t+4) i=run op x (t+2) (i+1) := by
      rw [two x (t+2),two x t,two x t,two x t]
      simp only [Int.add_assoc,show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,
        show (2:Int)+1=3 by decide,show (2:Int)+2=4 by decide]
      exact h _ _ _ _ _
    rw [show 2*(n.succ+1)=2*n+4 by omega,u,show 2*n+2=2*(n+1) by omega,ih]
    rw [show i+1+n=i+(↑(n+1:Nat) : Int) by omega]

theorem agree (op : Bin) (x y : Line) {r : Nat} (hr : 2≤r) (mod8 : r%8=1)
    (supp : ∀ z : Fin 2, (∃ j : Int, -(r:Int)≤j ∧ j≤r ∧ x j=z) ↔
      (∃ j : Int, -(r:Int)≤j ∧ j≤r ∧ y j=z))
    (border : ∀ j : Int, j≤1 ∨ (r:Int)-1≤j → x j=y j)
    (e : ∀ j : Int, j%8=7 ∨ j%8=1 → x j=y j) : apex op r x=apex op r y := by
  rcases classify op with ⟨z,hz⟩|hl|hd|hs|ht
  · by_cases found : ∃ j : Int, -(r:Int)≤j ∧ j≤r ∧ x j=z
    · obtain ⟨i,hi,hi',hx⟩ := found
      obtain ⟨j,hj,hj',hy⟩ := (supp z).mp ⟨i,hi,hi',hx⟩
      rw [apex_eq,apex_eq,reach_abs hz x (2*r) _ i hi (by omega) hx,
        reach_abs hz y (2*r) _ j hj (by omega) hy]
    have none := mt (supp z).mpr found
    apply apex_congr
    intro i l r'
    have a : x i ≠ z := fun t => found ⟨i,l,r',t⟩
    have b : y i ≠ z := fun t => none ⟨i,l,r',t⟩
    omega
  · rw [apex_eq,apex_eq,show 2*r=(2*r-1)+1 by omega,left hl,left hl,
      border _ (.inl (by omega)),border _ (.inl (by omega))]
  · rw [apex_eq,apex_eq,show 2*r=(2*r-1)+1 by omega,right hd,right hd,
      border _ (.inr (by omega)),border _ (.inr (by omega))]
  · exact residue hs x y _ mod8 e
  · rw [apex_eq,apex_eq,show 2*r=2*((r-1)+1) by omega,stable ht,stable ht]
    rw [show -(r:Int)+(↑(r-1:Nat):Int) = -1 by omega]
    change g op (x (-1)) (x 0) (x 1)=g op (y (-1)) (y 0) (y 1)
    rw [border (-1) (.inl (by omega)),border 0 (.inl (by omega)),border 1 (.inl (by omega))]
end KnotRoundTrip.Next.Binary

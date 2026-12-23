import KnotScan

/-! Insert the genuine three-colour Fox operation in an actual
degree-one, three-state triangle probe. At a power-of-three aperture,
the observation kills doubled input bits and reads an alternating
colour of the raw prefix, regardless of the doubled formula. -/
namespace KnotRoundTrip.FoxProbe
open PNP.TriangleSimulation
open Complexity
open scoped Classical
noncomputable section

abbrev C := ZMod 3
abbrev Line := ℤ → C
def fox (x y : C) := 2*x-y
theorem form (x y : C) : fox x y = -(x+y) := by revert x y;decide

def tick (x : Line) : Line := fun j => fox (x j) (x (j+1))
def run (x : Line) : ℕ → Line
  | 0 => x
  | n+1 => tick (run x n)

theorem add (x : Line) (r s : ℕ) : run x (r+s)=run (run x r) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc,run,ih];rfl

theorem row_step (x : Line) (n : ℕ) (j : ℤ) :
    merge fox (window (n+1) x j) = window n (tick x) j := by
  funext i
  change fox (x (j+i.val)) (x (j+↑(i.val+1:ℕ)))=_
  rw [show j+↑(i.val+1:ℕ)=j+i.val+1 by omega]
  rfl

theorem trace (x : Line) (n t : ℕ) (j : ℤ) :
    shrink fox n t (window (n+t) x j) = window n (run x t) j := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change shrink fox n t (merge fox (window (n+t+1) x j))=_
    rw [row_step,ih,show t+1=1+t by omega,add];rfl

theorem peak (r : ℕ) (x : Line) : apex fox r x=run x (2*r) (-(r:ℤ)) := by
  rw [apex,trace];simp [window]

theorem freshman (x : Line) (d : ℕ) (j : ℤ) :
    run x (3^d) j= -(x j+x (j+↑(3^d:ℕ))) := by
  induction d generalizing x j with
  | zero => simp only [pow_zero,Nat.cast_one,run,tick,form]
  | succ d ih =>
    let m := 3^d
    have size : 3^(d+1)=m+m+m := by rw [pow_succ];unfold m;omega
    have cubed : ∀ a b c d' : C, -((-(-(a+b) + -(b+c))) + (-(-(b+c) + -(c+d'))))= -(a+d') :=
      by decide
    rw [size,add,add]
    unfold m
    simp only [ih,Nat.cast_add,← add_assoc]
    exact cubed _ _ _ _

theorem propagate (x : Line) {r d : ℕ} (h : 2*r+1=3^d) (j : ℤ)
    (blank : x (j+↑(2*r+1:ℕ))=0) :
    run x (2*r) j=x j-run x (2*r) (j+1) := by
  have e := freshman x d j
  rw [← h,run,tick,form,blank,add_zero,neg_inj] at e
  exact eq_sub_of_add_eq e

def seed (a : Fin 5) : C := if a=1 then 1 else 0
def value (b : Bool) : C := if b then 1 else 0
def alt : Word → C
  | [] => 0
  | b::u => value b-alt u

theorem vacant (w : Word) (j : ℤ) (h : w.length < j) : initial seed w j = 0 := by
  obtain ⟨i,e⟩ : ∃ i : ℕ, j=Int.ofNat (i+1) := ⟨(j-1).toNat,by
    change j=↑((j-1).toNat+1:ℕ);omega⟩
  have le : w.length ≤ i := by rw [show Int.ofNat (i+1)=(i:ℤ)+1 from rfl] at e;omega
  rw [e,initial,symbolAt,List.getElem?_eq_none le]
  rfl

theorem untouched (w : Word) (t : ℕ) (j : ℤ) (h : w.length<j) :
    run (initial seed w) t j=0 := by
  induction t generalizing j with
  | zero => exact vacant w j h
  | succ t ih =>
    rw [run,tick,form,ih _ h,ih _ (by omega),add_zero,neg_zero]

theorem letter (u w : Word) (b : Bool) :
    initial seed (u++b::w) ((u.length:ℤ)+1)=value b := by
  rw [show (u.length:ℤ)+1=Int.ofNat (u.length+1) from rfl,initial,symbolAt,
    List.getElem?_append_right le_rfl,Nat.sub_self]
  cases b <;> rfl

theorem suffix (u w : Word) {r d : ℕ} (h : 2*r+1=3^d) (size : (u++w).length+2=r) :
    run (initial seed (u++w)) (2*r) ((u.length:ℤ)+1)=alt w := by
  induction w generalizing u with
  | nil => exact untouched _ _ _ (by simp)
  | cons b w ih =>
    rw [propagate _ h _ (vacant _ _ (by omega)),letter,alt]
    have e := ih (u++[b]) (by simpa using size)
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      Nat.cast_add,Nat.cast_one] at e
    rw [e]

theorem outside (w : Word) (j : ℤ) (le : j≤0) : initial seed w j=0 := by
  rcases j with (_|_) | j
  · rfl
  · contradiction
  · rfl

theorem march (w z : Word) {r d : ℕ} (h : 2*r+1=3^d)
    (a : w.length+2=r) (b : z.length+2=r)
    (same : apex fox r (initial seed w)=apex fox r (initial seed z)) :
    alt w=alt z := by
  rw [peak,peak] at same
  have line (n : ℕ) (lim : n≤r+1) :
      run (initial seed w) (2*r) (-(r:ℤ)+n)=run (initial seed z) (2*r) (-(r:ℤ)+n) := by
    induction n with
    | zero => simpa using same
    | succ n ih =>
      have eq := ih (by omega)
      have le : -(r:ℤ)+n ≤ 0 := by omega
      rw [propagate _ h _ (vacant _ _ (by omega)),propagate (initial seed z) h _
        (vacant _ _ (by omega)),outside w _ le,outside z _ le,zero_sub,zero_sub,neg_inj] at eq
      rwa [show -(r:ℤ)+↑(n+1:ℕ) = -(r:ℤ)+n+1 by omega]
  have eq := line (r+1) le_rfl
  rw [show -(r:ℤ)+↑(r+1:ℕ)=1 by omega] at eq
  exact (suffix [] w h a).symm.trans (eq.trans (suffix [] z h b))

theorem observe (w z : Word) {k d : ℕ} (hi : 3≤k) (len : w.length=z.length)
    (size : 2*(w.length+2)+1=3^d) (eq : signature k w=signature k z) : alt w=alt z := by
  let pool := (Finset.univ : Finset C).toList
  have cover : ∀ a, a∈pool := by simp [pool]
  have fit : pool.length≤k := by simpa only [pool,Finset.length_toList,Finset.card_univ,C,ZMod.card] using hi
  let flag := fun a => decide (a=apex fox (w.length+2) (initial seed w))
  have cap := capture_table pool cover fox seed flag (d:=1) (by decide) (by omega : 1≤k) fit
  have e := cap.constant_on_types eq
  simp only [flag,radius,pow_one,← len,decide_true,eq_comm (a:=true),decide_eq_true_eq] at e
  exact march w z size rfl (by omega) e.symm

theorem paired (x p : Word) : alt (pair x p)=alt p-1 := by
  induction x with
  | nil =>
    change alt (false::true::p)=_
    rw [alt,alt,show value false=0 from rfl,show value true=1 from rfl];abel
  | cons b x ih => rw [pair_cons_eq,alt,alt,sub_sub_cancel,ih]

theorem single (l r : Word) : alt (l++false::r) ≠ alt (l++true::r) := by
  induction l with
  | nil =>
    simp only [List.nil_append,alt,ne_eq,sub_left_inj]
    decide
  | cons a l ih =>
    simp only [List.cons_append,alt,ne_eq,sub_right_inj]
    exact ih

open VerifierLift.Inventory.Genuine

def family : ℕ → ℕ
  | 0 => 77
  | i+1 => 729*family i+806

theorem window_size (i : ℕ) : 84*family i+93=3^(6*i+8) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 6*(i+1)+8=(6*i+8)+6 by omega,pow_add,show 3^6=729 from rfl,family]
    omega

theorem expires (i k : ℕ) (hi : 3≤k) (a b : Pattern (family i)) (s : Tail (family i)) :
    LivePairs.view k (point false a s) ≠ LivePairs.view k (point true b s) := by
  let u := word a
  let v := word b
  let l := addr false s
  let r := addr true s
  have len : (pair u l).length=(pair v r).length := by
    rw [pair_length,pair_length];unfold u l v r;rw [size,size,prefix_length,prefix_length]
  have power : 2*((pair u l).length+2)+1=3^(6*i+8) := by
    rw [pair_length];unfold u l;rw [size,prefix_length,← window_size];omega
  intro eq
  have hit := observe _ _ hi len power eq
  rw [paired,paired,sub_left_inj] at hit
  exact single [] (List.ofFn s) hit

end
end KnotRoundTrip.FoxProbe

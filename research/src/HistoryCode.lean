import WallFamily

/-!
A different width may be used at each informative crossing. Give the
receiver the least width retaining the current head positions and all
nonblank writable cells. The price includes the width itself. No report,
delimiter, or stopping time is supplied for free.
-/
namespace Elevator.History
open Complexity KnotRoundTrip.Next Multiple
open scoped Classical
noncomputable section
variable {n S s : ℕ} {M : TM n}
abbrev Word := List (Fin 2)
abbrev Letter (M : TM n) (S : ℕ) := Fin (single M S).states

def expand (M : TM n) (S : ℕ) {s : ℕ} (q : Frame M s) : Letter M S :=
  Fintype.equivFin (Frame M S)
    (q.1, (fun i => pack S (restore (q.2.1 i))), pack S (restore q.2.2))

theorem back (q : Cache s) : pack s (restore q) = q := by
  apply Prod.ext
  · apply Fin.ext
    change min q.1.val (s+1)=q.1.val
    exact min_eq_left (Nat.le_of_lt_succ q.1.isLt)
  · funext i
    change (restore q).cells i.val=q.2 i
    simp only [restore, dite_eq_left i.isLt]

def fits (M : TM n) (S : ℕ) (z : Letter M S) (s : ℕ) :=
  ∃ p : Frame M s, expand M S p=z
theorem exists_width (M : TM n) (S : ℕ) (z : Letter M S) : ∃ s, fits M S z s := by
  obtain ⟨p,rfl⟩ := (Fintype.equivFin (Frame M S)).surjective z
  exact ⟨S,p,by simp only [expand,back];rfl⟩

def width (M : TM n) (S : ℕ) (z : Letter M S) := Nat.find (exists_width M S z)
def small (M : TM n) (S : ℕ) (z : Letter M S) : Frame M (width M S z) :=
  (Nat.find_spec (exists_width M S z)).choose
theorem original (M : TM n) (S : ℕ) (z : Letter M S) : expand M S (small M S z) = z :=
  (Nat.find_spec (exists_width M S z)).choose_spec

def data (M : TM n) (s : ℕ) : Frame M s ↪ (Fin (exponent M s) → Fin 2) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.le_succ _).trans (Multiple.width M s)))

def header (s : ℕ) : Word := List.replicate s 0 ++ [1]
def packet (M : TM n) {s : ℕ} (p : Frame M s) : Word :=
  header s ++ List.ofFn (data M s p)
def word (M : TM n) (S : ℕ) (z : Letter M S) := packet M (small M S z)

theorem header_eq {a b : ℕ} (x y : Word) (h : header a ++ x=header b ++ y) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [header,List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [header,List.replicate_succ] at h
    | succ b =>
      apply congrArg Nat.succ
      apply ih
      exact (List.cons.inj (show (0:Fin 2)::(header a++x)=0::(header b++y) by
        simpa only [header,List.replicate_succ,List.cons_append] using h)).2

theorem packet_eq {a b : ℕ} (u : Frame M a) (v : Frame M b) (x y : Word)
    (h : packet M u ++ x=packet M v ++ y) : expand M S u=expand M S v := by
  simp only [packet,List.append_assoc] at h
  have t := header_eq _ _ h
  subst b
  have f := List.append_inj_left (List.append_cancel_left h) (by simp only [List.length_ofFn])
  have eq := (data M a).injective (List.ofFn_injective f)
  rw [eq]

theorem unique {u v : Letter M S} (x y : Word)
    (h : word M S u ++ x=word M S v ++ y) : u=v := by
  exact (original _ _ u).symm.trans
    ((packet_eq (S:=S) (small M S u) (small M S v) _ _ h).trans (original _ _ v))

theorem reflect {u v : List (Letter M S)}
    (p : u.flatMap (word M S) <+: v.flatMap (word M S)) : u <+: v := by
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons a u ih =>
    obtain ⟨z,h⟩ := p
    cases v with
    | nil =>
      have len := congrArg List.length h
      simp [word,packet,header] at len
    | cons b v =>
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc] at h
      have eq := unique _ _ h
      subst b
      exact List.cons_prefix_cons.mpr ⟨rfl,ih ⟨_,List.append_cancel_left h⟩⟩

def price (M : TM n) (s : ℕ) := s+1+exponent M s
theorem length (M : TM n) (S : ℕ) (z : Letter M S) :
    (word M S z).length=price M (width M S z) := by
  simp only [word,packet,header,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil,List.length_ofFn,price]

theorem lean_price (h : s≤S) : price M s ≤ price M S := by
  unfold price exponent
  exact Nat.add_le_add (Nat.succ_le_succ h)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))) _)

theorem linear (M : TM n) (s : ℕ) : price M s ≤ (Multiple.constant M+1)*(s+1) := by
  have q := Multiple.linear M s
  rw [price,Nat.add_mul,one_mul]
  omega

end
end Elevator.History
#print axioms Elevator.History.reflect
#print axioms Elevator.History.linear

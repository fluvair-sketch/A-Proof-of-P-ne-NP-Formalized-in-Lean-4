import DChannel

/-! A quantitative collision lower bound. It counts ordered pairs
of actual data sets, not program states or addresses with no witness.
Every charged pair has a nonzero three-strand and five-strand signal. -/
namespace KnotRoundTrip.Next.Inside
open Complexity BarrierRoundTrip
open PNP.ClockBridge
open Thread (Built)
open Register (Gate)
open Plain (sound)
open Tape (accepts realizes)
open Finset
open scoped Classical
noncomputable section

theorem collisions {A B : Type} [Fintype A] [Fintype B] (key : A → B)
    (charge : A → A → ℕ) (h : ∀ u v, u≠v → key u=key v → 1≤charge u v) :
    Fintype.card A ^ 2 ≤ Fintype.card B * (Fintype.card A + ∑ u, ∑ v, charge u v) := by
  let n := fun j => ∑ i, if key i=j then (1:ℕ) else 0
  have complete : ∑ j, n j=Fintype.card A := by
    unfold n;rw [sum_comm];simp
  have double : ∑ j, n j^2=∑ i, n (key i) := by
    calc
      _ = ∑ j, (∑ i, if key i=j then (1:ℕ) else 0)*n j :=
        sum_congr rfl (fun j _ => pow_two _)
      _ = _ := by simp_rw [sum_mul];rw [sum_comm];simp
  have c := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℕ)) n
  simp only [one_mul,one_pow,complete,sum_const,card_univ,smul_eq_mul,mul_one,double] at c
  have bound (i : A) : n (key i)≤1+∑ v,charge i v := by
    calc
      _ ≤ ∑ v, ((if v=i then 1 else 0)+charge i v) := by
        apply sum_le_sum
        intro v _
        by_cases u : v=i
        · simp [u]
        by_cases z : key v=key i
        · simpa [u,z] using h i v (Ne.symm u) z.symm
        simp [z]
      _ = _ := by rw [sum_add_distrib];simp
  have z := sum_le_sum (s:=univ) fun i _ => bound i
  rw [sum_add_distrib] at z
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at z
  simpa using c.trans (Nat.mul_le_mul_left _ z)

variable {M : OneHead} {g : W → W} {D : Gate} {k d : ℕ}

def taken (g : W → W) (D : Gate) (u v : Data k) : ℕ :=
  if trace g D u v then 1 else 0

def volume (M : OneHead) (D : Gate) (g : W → W) (k d : ℕ) :=
  ∑ u : ↥(easy M k d), ∑ v : ↥(easy M k d), taken g D u.val v.val

def detTotal (M : OneHead) (D : Gate) (g : W → W) (k d : ℕ) :=
  ∑ u : ↥(easy M k d), ∑ v : ↥(easy M k d),
    let x := source u.val v.val
    if u=v then 0 else (JointLink.linked JointLink.Y x (g x) (D x)).natAbs

theorem charged (M : OneHead) (D : Gate) (g : W → W) (k d : ℕ) :
    16*volume M D g k d ≤ detTotal M D g k d := by
  unfold volume detTotal
  rw [mul_sum]
  refine sum_le_sum (fun u _ => ?_)
  rw [mul_sum]
  refine sum_le_sum (fun v _ => ?_)
  by_cases p : trace g D u.val v.val
  · have ne : u≠v := fun e => p.1 (congrArg Subtype.val e)
    have a := p.2.2.2.2.2.2.1
    simp only [taken,ite_eq_left p,ite_eq_right ne,mul_one]
    omega
  rw [taken,ite_eq_right p,mul_zero];exact Nat.zero_le _

theorem trade (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (impl : realizes M D) (k d : ℕ) :
    (easy M k d).card^2 ≤ amount M k d*((easy M k d).card+volume M D g k d) ∧
    16*(easy M k d).card^2 ≤ amount M k d*(16*(easy M k d).card+detTotal M D g k d) := by
  let E := easy M k d
  have h (u : ↥E) : short M d u.val := (mem_filter.mp u.property).2
  choose time idx data using h
  let key (u : ↥E) : Index M k d :=
    (idx u,Tape.code M d (path M u.val (time u) (idx u)))
  have real (u v : ↥E) (ne : u≠v) (e : key u=key v) : 1≤taken g D u.val v.val := by
    have left : idx u=idx v := congrArg Prod.fst e
    have right : Tape.code M d (path M u.val (time u) (idx u))=
        Tape.code M d (path M v.val (time v) (idx v)) := congrArg Prod.snd e
    have raw := Tape.separate M (data u).2 (data v).2 right
    rw [← left] at raw
    obtain ⟨m,yes⟩ := Tape.splice (paste M u.val v.val (idx u)) (data u).1 (data v).1 raw
    obtain ⟨r,ok⟩ := impl (source u.val v.val) (Guard.start (source u.val v.val))
    have cert := hit b s (fun a => ne (Subtype.ext a)) (Tape.consistent ok yes)
    rw [taken,ite_eq_left cert]
  have a := collisions key (fun u v => taken g D u.val v.val) real
  rw [Fintype.card_coe,card] at a
  refine ⟨a,(Nat.mul_le_mul_left 16 a).trans ?_⟩
  rw [mul_left_comm,Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (charged M D g k d) _)

end
end KnotRoundTrip.Next.Inside

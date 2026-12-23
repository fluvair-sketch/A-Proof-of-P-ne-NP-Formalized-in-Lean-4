import TwinExact
import QMany

/-! The physical TM in this file is given just the full middle
string. Neither a generated endpoint nor an address appears on its
input tape. Its question is whether at least one of two explicit
early tickets is released. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip PNP.ClockBridge
open Stars (W)
open Inside (Data populationSize population cuts span)
open Register (Gate)
open Thread (Public Built)
open Finset
open scoped Classical
noncomputable section

def permits (D : Gate) : Language := {m | ¬∀ i, D m (ticket m i)=true}
theorem quick_permits {D : Gate} (p : Public D) : permits D∈P := by
  have t (i) : FPPred (fun z => D z (ticket z i)=true) :=
    (p.comp (mem_FP_pair id_mem_FP (ticket_fp i))).of_iff (fun z => by simp)
  apply FPPred.mem_P
  exact (t false).and (t true) |>.not.of_iff fun z => by simp [permits]

variable {g : W → W} {D : Gate} {n k : ℕ} {M : TM n} {T S : ℕ → ℕ}

theorem diag (b : ∀ x, Built x (g x)) (s : Center.safe g paths D) (u : Data k) :
    Inside.source u u∉permits D := by
  intro claimed
  apply claimed
  intro i
  have low := lower (Inside.blank u u) (mt (Inside.switch u u).mp (fun ne => ne rfl)) i
  exact (Center.replies b).mp s _ _ ⟨_,arm _ i,low⟩

theorem off (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    {u v : Data k} (ne : u≠v) (refused : Inside.source u v∉permits D) :
    3≤Center.observed g D (Inside.source u v) (text (Inside.source u v) false) ∧
    7≤price g D (Inside.source u v) := by
  have t := large_at b s (Inside.blank u v) ((Inside.switch u v).mpr ne)
    ((not_not.mp refused) : ∀ i, D (Inside.source u v) (ticket (Inside.source u v) i)=true)
  exact ⟨t.1,t.2.1⟩

theorem paste (P : OneHead) (u v : Data k) (i : Fin (Inside.Direct.B k)) :
    Tape.Mix P (Inside.Direct.atCut k i) true
      (P.start (Inside.source u u)) (P.start (Inside.source v v)) (P.start (Inside.source u v)) := by
  have e (a b : Data k) : Inside.source a b=(Inside.left a).encode++
      ((Inside.center k).encode++(Inside.half b).encode) := by
    rw [Inside.source,Inside.formula,CNF.encode_append,CNF.encode_append]
  rw [e u u,e v v,e u v]
  refine Floor.mix_tape _ _ _ _ _ _ (Inside.ruler k+i.val) (by rw [Inside.Direct.left_len,
    Inside.Direct.left_len]) (by rw [Inside.Direct.left_len];omega) ?_
  have r := (Inside.gap k).1
  have t := i.isLt
  unfold cuts at r;unfold Inside.Direct.B at t
  rw [List.length_append,Inside.Direct.left_len];omega

def signals (g : W → W) (D : Gate) (u v : Data k) :=
  u≠v ∧ 3≤Center.observed g D (Inside.source u v) (text (Inside.source u v) false) ∧
    7≤price g D (Inside.source u v)
def frequency (g : W → W) (D : Gate) (k : ℕ) :=
  Inside.Comparisons.count (signals (k:=k) g D)

theorem rate (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (h : M.DecidesInTimeSpace (permits D) T S) (k : ℕ) :
    let N := span k
    let a := Multiple.exponent M (S N)
    let n := populationSize k
    let c := Inside.Direct.B k
    (n^2)^(n*c) ≤ (n+2*frequency g D k)^(n*c)*2^(a*(n*T N)) := by
  let N := span k
  let a := Multiple.exponent M (S N)
  obtain ⟨P,alphabet,f⟩ := Multiple.fixed_length h N
  have r (u : Data k) : ∃ j, j≤T N ∧ Tape.accepts P (P.start (Inside.source u u)) j := by
    obtain ⟨j,c,e⟩ := f _ (Inside.dimension u u)
    rw [decide_eq_true (diag b s u)] at e
    exact ⟨j,c,e⟩
  choose t cap accept using r
  have issue (u v : Data k) (i : ℕ) (e : Tape.accepts P (P.start (Inside.source u v)) i) :
      u=v ∨ signals g D u v := by
    by_cases eq : u=v
    · exact .inl eq
    obtain ⟨_,_,z⟩ := f _ (Inside.dimension u v)
    exact .inr ⟨eq,off b s eq (of_decide_eq_true (Tape.consistent z e))⟩
  have q := Inside.Comparisons.lower Inside.source (Inside.Direct.atCut k) (Inside.Direct.once k)
    (paste P) (time:=t) accept (signals g D) issue
  have lim : (∑ u,t u) ≤ populationSize k*T N := by
    have e := sum_le_sum (s:=univ) fun u _ => cap u
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,population,populationSize] using e
  have up : P.states^(∑ u,t u) ≤ 2^(a*(populationSize k*T N)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ((Nat.le_succ _).trans alphabet) _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) lim)
  exact q.trans (Nat.mul_le_mul_left _ up)

theorem many (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (h : M.DecidesInTimeSpace (permits D) T S) (pos : 0<k) {d : ℕ}
    (short : Multiple.exponent M (S (span k))*T (span k)+d*Inside.Direct.B k≤32*k^7) :
    populationSize k*(2^d-1) ≤ 2*frequency g D k := by
  rw [show 32*k^7=k^3*Inside.Direct.B k by unfold Inside.Direct.B;ring] at short
  exact Floor.multiply (Nat.mul_pos (by decide) (Nat.pow_pos pos)) short (rate b s h k)

theorem alternative (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (h : M.DecidesInTimeSpace (permits D) T S) (k : ℕ) :
    (∃ u v : Data k, signals g D u v) ∨
    32*k^7≤Multiple.exponent M (S (span k))*T (span k) := by
  by_cases e : ∃ u v : Data k, signals g D u v
  · exact .inl e
  right
  obtain ⟨P,alphabet,f⟩ := Multiple.fixed_length h (span k)
  have r (u : Data k) :
      ∃ j, j≤T (span k) ∧ Tape.accepts P (P.start (Inside.source u u)) j := by
    obtain ⟨j,c,t⟩ := f _ (Inside.dimension u u)
    rw [decide_eq_true (diag b s u)] at t
    exact ⟨j,c,t⟩
  choose time cap ok using r
  have only (u v : Data k) (i : ℕ) (q : Tape.accepts P (P.start (Inside.source u v)) i) : u=v := by
    obtain ⟨_,_,t⟩ := f _ (Inside.dimension u v)
    by_contra ne
    exact e ⟨u,v,ne,off b s ne (of_decide_eq_true (Tape.consistent t q))⟩
  have z := Inside.priced Inside.source (Inside.Direct.atCut k) (Inside.Direct.once k) (paste P)
    (time:=time) ok only
  have p := Inside.from_bits ((Nat.le_succ _).trans alphabet) z
  rw [show k^3*Inside.Direct.B k=32*k^7 by unfold Inside.Direct.B;ring] at p
  have lim : (∑u,time u)≤populationSize k*T (span k) := by
    have z := sum_le_sum (s:=univ) fun u _ => cap u
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,population,populationSize] using z
  have c := p.trans (Nat.mul_le_mul_left _ lim)
  rw [mul_left_comm (Multiple.exponent _ _)] at c
  exact Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos _)

end
end KnotRoundTrip.Next.Twin

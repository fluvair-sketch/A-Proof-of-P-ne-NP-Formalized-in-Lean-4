import FenceMachine

/-! Compress only forced control transitions. A variable length
crossing record includes every writable cell and head that still
matters to the simulation. No repeated use at a different time is
mistaken for a second simultaneous point of crossing. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

open Elevator.History (word Profile price Uses)
open Elevator.Horizontal (stopped)
variable {m r : ℕ} {M : TM r}
variable (D : Tested M m)
def encoded (i : Fin (cuts m)) (u : Row m) : Elevator.History.Word :=
  (Elevator.Horizontal.reduced (history D i) u).flatMap (word M D.S)
def long (u : Row m) := ∀ i, m/2<(encoded D i u).length

theorem free (i : Fin (cuts m)) : Inside.Coding.independent (encoded D i) :=
  fun u v h => Elevator.Horizontal.irreducible _ (independent D i) u v
    (Elevator.History.reflect (M:=M) (S:=D.S) h)

theorem short (i : Fin (cuts m)) (k : ℕ) :
    (univ.filter fun u => (encoded D i u).length≤k).card≤2^k := by
  let T := univ.filter fun u => (encoded D i u).length≤k
  let f := fun u : ↥T => encoded D i u.val
  have p : Inside.Coding.independent f := fun u v h => Subtype.ext (free D i _ _ h)
  have l (u : ↥T) : (f u).length≤k := (mem_filter.mp u.property).2
  have t := Inside.Coding.clean_kraft f p k l
  have v := sum_le_sum (s:=univ) (f:=fun _ : ↥T => (1:ℕ))
    (g:=fun u => 2^(k-(f u).length)) (fun _ _ => Nat.two_pow_pos _)
  simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one,T] using v.trans t

def rare := univ.biUnion (fun i => univ.filter fun u : Row m => (encoded D i u).length≤m/2)

theorem rare_count : (rare D).card≤cuts m*2^(m/2) := by
  apply card_biUnion_le.trans
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => short D i (m/2))

theorem typical {u : Row m} (h : u∉rare D) : long D u := by
  intro i
  exact lt_of_not_ge fun b => h (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,b⟩⟩)

theorem many {u : Row m} (h : long D u) (pos : 0<m) :
    14*m^2<∑ i, (encoded D i u).length := by
  have y := sum_le_sum (s:=univ) (f:=fun _ : Fin (cuts m) => m/2+1)
    (g:=fun i => (encoded D i u).length) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at y
  have p := Nat.mul_lt_mul_of_pos_left (show m < 2*(m/2+1) by omega)
    (by positivity : 0<14*m)
  rw [show 14*m*m=14*m^2 by ring,←mul_assoc,show 14*m*2=cuts m by unfold cuts;ring] at p
  exact p.trans_le y

def cost (u : Row m) (j : ℕ) :=
  (word M D.S (orbit D.P.next (j+1) (D.P.start (panel u u))).control).length

theorem local_price (u : Row m) {s : ℕ → ℕ} (ok : Profile M (panel u u) (D.time u) s)
    {j : ℕ} (t : j<D.time u) : cost D u j ≤ price M (s j) := by
  obtain ⟨_,run,_⟩ := (D.real u _).mpr rfl
  obtain ⟨c,f⟩ := Elevator.History.earlier_cfg run (Nat.succ_le_of_lt t)
  have p := limit ((D.real u _).mpr rfl) (D.bound u)
  have e := (Multiple.aligned p .refl (Multiple.initial _ _ _) f).control
  unfold cost Tested.P
  rw [e];exact Elevator.History.cheap (M:=M) (ok j t c f) _

theorem area {u : Row m} (h : long D u) (pos : 0<m) {s : ℕ → ℕ}
    (ok : Profile M (panel u u) (D.time u) s) :
    14*m^2 < (Multiple.constant M+1)*∑ j ∈ range (D.time u), (s j+1) := by
  have p := Elevator.History.all_cuts (P:=D.P) (word M D.S) (border m) (once m)
    (history D) (D.P.start (panel u u)) (D.time u)
  have l : 14*m^2 < ∑ j ∈ range (D.time u), cost D u j := (many D h pos).trans_le p
  rw [Finset.mul_sum]
  exact l.trans_le (sum_le_sum fun j hj =>
    (local_price D u ok (mem_range.mp hj)).trans (Elevator.History.linear _ _))

def heavy (M : TM r) (u : Row m) :=
  ∀ t, stopped M (panel u u) t → ∀ s, Profile M (panel u u) t s →
    14*m^2 < (Multiple.constant M+1)*∑ j∈range t, (s j+1)

theorem paid {u : Row m} (t : long D u) (pos : 0<m) : heavy M u := by
  intro j p
  rw [(D.real _ _).mp p];exact fun _ h => area D t pos h

end
end KnotRoundTrip.Next.Fence

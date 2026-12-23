import FenceHistory

/-! The same sequence works for every deterministic transition
table. The local validity hypothesis is imposed separately at
each size. A table is free to diverge on all other inputs. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

open Elevator.History (Book machine named Profile)
open Elevator.Horizontal (stopped)
variable {m r : ℕ} {M : TM r}

def ready (m : ℕ) := 0<m ∧ cuts m < 2^(m/4)
theorem eventual : ∃ k, ∀ m≥k, ready m := by
  obtain ⟨K,p⟩ := Turns.poly (112*(Polynomial.X+1))
  refine ⟨4*K+1,fun m t => ⟨by omega,?_⟩⟩
  have v := p (m/4) (by omega)
  have h : 112*(m/4+1)<2^(m/4) := by simpa using v
  unfold cuts;omega

def bad (M : TM r) (m : ℕ) : Finset (Row m) :=
  if h : solves M m then rare (prepare h) else ∅

theorem small (M : TM r) (m : ℕ) : (bad M m).card≤cuts m*2^(m/2) := by
  rw [bad];split
  · exact rare_count _
  simp
theorem safe (t : solves M m) {u : Row m} (a : u∉bad M m) (p : 0<m) : heavy M u := by
  rw [bad,dite_eq_left t] at a
  exact paid _ (typical _ a) p

theorem normalize (t : solves M m) : solves M.normalize m := by
  intro u v
  obtain ⟨c,j,p,h,r⟩ := t u v
  exact ⟨M.normalizeCfg c,j,by rw [←M.normalize_initCfg];exact M.normalize_reachesIn p,
    (M.normalize_halted _).mpr h,r⟩
theorem back {a : Row m} (t : heavy (machine (named M)) a) : heavy M a := by
  intro j p s h
  have e := t _ (Elevator.History.unchanged_time p) _ (Elevator.History.unchanged_space p h)
  rw [show Multiple.constant (machine (named M))=Multiple.constant M from
    Elevator.History.unchanged_constant M] at e
  exact e

theorem capacity (t : ready m) :
    2^(m/4)*(cuts m*2^(m/2)) < 2^m := by
  have l := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right t.2 (Nat.two_pow_pos (m/2))) (Nat.two_pow_pos (m/4))
  rw [←pow_add,←pow_add] at l
  exact l.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem simultaneous {A : Type} [Fintype A] (F : A → Book) (t : ready m)
    (p : Fintype.card A≤2^(m/4)) :
    ∃ u : Row m, ∀ a, u∉bad (machine (F a)) m := by
  let B (a : A) := bad (machine (F a)) m
  have e := sum_le_sum (s:=univ) (fun a _ => small (machine (F a)) m)
  rw [sum_const,card_univ,smul_eq_mul] at e
  have k : (univ.biUnion B).card<(univ : Finset (Row m)).card := by
    rw [card_univ,show Fintype.card (Row m)=2^m from by simp [Row]]
    exact (card_biUnion_le.trans (e.trans (Nat.mul_le_mul_right _ p))).trans_lt (capacity t)
  obtain ⟨u,_,q⟩ := exists_mem_notMem_of_card_lt_card k
  exact ⟨u,fun a v => q (mem_biUnion.mpr ⟨a,mem_univ _,v⟩)⟩

set_option synthInstance.maxSize 2048 in
theorem indexed : Countable Book := by
  unfold Book Elevator.History.Table
  infer_instance

theorem shared :
    ∃ x : ∀ m, Row m, ∀ r (M : TM r), ∃ n, ∀ m≥n,
    solves M m → heavy M (x m) := by
  let _ : Countable Book := indexed
  by_cases h : Nonempty Book
  · let _ := h
    obtain ⟨f,v⟩ := exists_surjective_nat Book
    have g (m : ℕ) : ∃ u : Row m, ready m → ∀ i < 2^(m/4), u∉bad (machine (f i)) m := by
      by_cases t : ready m
      · obtain ⟨u,s⟩ := simultaneous (fun i : Fin (2^(m/4)) => f i) t (Fintype.card_fin _).le
        exact ⟨u,fun _ i k => s ⟨i,k⟩⟩
      exact ⟨fun _ => false,fun a => (t a).elim⟩
    choose x ok using g
    obtain ⟨K,q⟩ := eventual
    refine ⟨x,fun r M => ?_⟩
    obtain ⟨i,l⟩ := v (named M)
    refine ⟨K+4*i,fun m j a => ?_⟩
    have t := q m (by omega)
    have e := ok m t i ((show i≤m/4 by omega).trans_lt Nat.lt_two_pow_self)
    rw [l] at e
    exact back (safe (M:=machine (named M)) (normalize a) e t.1)
  exact ⟨fun _ _ => false,fun _ M => (h ⟨named M⟩).elim⟩

end
end KnotRoundTrip.Next.Fence

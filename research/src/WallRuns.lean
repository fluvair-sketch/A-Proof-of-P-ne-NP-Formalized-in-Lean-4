import WallSpan
import CutMachine

/-! Every machine is selected before the input data tables. Both
local tapes remain available to their owners, and the splicing
test allows any number of head changes and unequal return times. -/
namespace Elevator.Wall
open Complexity Complexity.SAT Finset
open KnotRoundTrip.Next PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {k l : ℕ} {P : OneHead} {t : Inside.Data k → ℕ}
    {M : TM l} {T S : ℕ → ℕ}

def history (P : OneHead) (t : Inside.Data k → ℕ)
    (i : Fin (Inside.cuts k)) (u : Inside.Data k) :=
  Tape.trail P (wall k i) (t u) (P.start (input u u))

structure Exact (P : OneHead) (t : Inside.Data k → ℕ) : Prop where
  diag (u) : Horizontal.positive P (input u u) (t u)
  off (u v : Inside.Data k) (r) : Horizontal.positive P (input u v) r → u=v

theorem sep (ok : Exact P t) (i : Fin (Inside.cuts k)) :
    Inside.Coding.independent (history P t i) := by
  intro u v e
  let Q := Horizontal.flipResult P
  have a (x) : Tape.accepts Q (Q.start (input x x)) (t x) :=
    (Horizontal.normal P _ _).mpr (ok.diag _)
  unfold history at e
  rw [← Horizontal.same_trail P (P.start (input u u)),← Horizontal.same_trail P (P.start (input v v))] at e
  rcases Tape.initial_splice (paste Q u v i) (paste Q v u i) (a u) (a v) e with ⟨r,x⟩|⟨r,x⟩
  · exact ok.off u v r ((Horizontal.normal P _ _).mp x)
  · exact (ok.off v u r ((Horizontal.normal P _ _).mp x)).symm

theorem actual (run : M.DecidesInTimeSpace Circuit.closed T S) (k : ℕ) :
    let P := Multiple.single M (S (N k))
    ∃ t : Inside.Data k → ℕ, Exact P t ∧
      (∀ u j, Horizontal.stopped M (input u u) j ↔ j=t u) ∧
      (∀ u, t u≤T (N k)) := by
  intro P
  have one (u : Inside.Data k) :
      ∃ j, Horizontal.positive P (input u u) j ∧
        (∀ r, Horizontal.stopped M (input u u) r ↔ r=j) ∧ j≤T (N k) := by
    let x := input u u
    obtain ⟨c,j,le,a,b,p,_⟩ := run.2 x
    have size : x.length=N k := dimension u u
    have space : ∀ d, M.reaches (M.initCfg x) d → d.WithinDecisionSpace x.length (S (N k)) := by
      rw [← size];exact run.1 x
    have sim := Multiple.simulation space a b
    have good : c.output.cells 1=Γ.one := p ((language u u).mpr rfl)
    refine ⟨j,?_,fun r => ?_,by rwa [size] at le⟩
    · exact sim.trans (by simp [good])
    · exact ⟨fun ⟨_,start,endAt⟩ => Horizontal.unique_time start a endAt b,fun e => e.symm ▸ ⟨_,a,b⟩⟩
  choose t pos real cap using one
  refine ⟨t,⟨pos,?_⟩,real,cap⟩
  intro u v j a
  obtain ⟨_,_,e⟩ := Multiple.local_step run (N k) _ (dimension u v)
  by_contra neq
  have no : input u v∉Circuit.closed := mt (language _ _).mp neq
  rw [decide_eq_true no] at e
  exact Bool.false_ne_true (Tape.consistent a e)

def cost (P : OneHead) (t : Inside.Data k → ℕ) (i : Fin (Inside.cuts k)) (u : Inside.Data k) :=
  (Horizontal.reduced (history P t i) u).length

def bill (P : OneHead) (t : Inside.Data k → ℕ) (u : Inside.Data k) :=
  ∑ i, cost P t i u

theorem pay (P : OneHead) (t : Inside.Data k → ℕ) (u : Inside.Data k) : bill P t u≤t u := by
  apply le_trans _ (Tape.pay P (P.start (input u u)) _ (once k) (t u))
  exact Finset.sum_le_sum fun i _ => Horizontal.short (history P t i) [] (history P t i u)

theorem mean (ok : Exact P t) {b : ℕ} (bits : P.states≤2^b) :
    Inside.populationSize k*(64*k^7) ≤ b*∑ u,bill P t u := by
  have pos : 0<P.states := Fin.pos P.entry
  have each (i : Fin (Inside.cuts k)) : Inside.populationSize k*k^3 ≤ b*∑ u,cost P t i u := by
    have h := Inside.Coding.clean_rate _ (Horizontal.irreducible _ (sep ok i))
      pos (Inside.population k)
    have q := h.trans (Nat.pow_le_pow_left bits _)
    rw [Inside.population,← pow_mul,← pow_mul] at q
    have e := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp q
    rw [Nat.mul_comm (k^3)] at e
    exact e
  have q := Finset.sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,sum_comm] at q
  unfold bill
  rw [show Inside.cuts k*(Inside.populationSize k*k^3)=Inside.populationSize k*(64*k^7)
    by unfold Inside.cuts;ring] at q
  exact q

theorem rate (run : M.DecidesInTimeSpace Circuit.closed T S) (k : ℕ) :
    64*k^7 ≤ Multiple.exponent M (S (N k))*T (N k) := by
  obtain ⟨t,ok,_,bound⟩ := actual run k
  let P := Multiple.single M (S (N k))
  have high : ∑ u,bill P t u≤Inside.populationSize k*T (N k) := by
    have q := Finset.sum_le_sum (s:=univ) (fun u _ => (pay P t u).trans (bound u))
    simpa only [sum_const,card_univ,Inside.population,Inside.populationSize,smul_eq_mul] using q
  have r := mean ok ((Nat.le_succ _).trans (Multiple.width M _))
  have g := r.trans (Nat.mul_le_mul_left _ high)
  rw [mul_left_comm (Multiple.exponent _ _)] at g
  exact Nat.le_of_mul_le_mul_left g (Nat.two_pow_pos _)

theorem floor (run : M.DecidesInTimeSpace Circuit.closed T S) (m : ℕ) :
    ∃ N>m, 64^4*N^7≤28000^7*(Multiple.constant M*((S N+1)*T N))^4 := by
  let k := m+1
  have pos : 0<k := by unfold k;omega
  have a := rate run k
  have p := a.trans (Nat.mul_le_mul_right (T (N k)) (Multiple.linear M _))
  rw [Nat.mul_assoc (Multiple.constant _) _ _] at p
  obtain ⟨lo,hi⟩ := bounds k pos
  have b : k≤k^4 := Nat.le_self_pow (by decide) _
  refine ⟨N k,by unfold k at *;omega,?_⟩
  calc
    64^4*N k^7 ≤ 64^4*(28000*k^4)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = 28000^7*(64*k^7)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _)

end
end Elevator.Wall
#print axioms Elevator.Wall.sep
#print axioms Elevator.Wall.actual
#print axioms Elevator.Wall.mean
#print axioms Elevator.Wall.floor

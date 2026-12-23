import VolumeMain
import OutsideWall
import Complexitylib.Classes.P.NormalForm

/-! Direct negative control. The same arbitrary-prefix counting
inequality and the same weighted informative-crossing price also
apply to the polynomial control on all these boards. -/
namespace Elevator.Benchmark
open Complexity Finset KnotRoundTrip.Next Wall History
open PNP.ClockBridge
open scoped Classical
noncomputable section

variable {n k s : ℕ} {M : TM n} {L : Language} {T : ℕ → ℕ}
theorem observed (p : Outside.agrees L) (run : M.DecidesInTime L T) (k : ℕ) :
    let P := Multiple.single M (T (N k))
    ∃ t : Inside.Data k → ℕ, Exact P t ∧
      (∀ u j, Horizontal.stopped M (Wall.input u u) j ↔ j=t u) ∧
      (∀ u, t u≤T (N k)) := by
  intro P
  have cert := TM.decidesInTimeSpace_of_decidesInTime run
  have law (u v : Inside.Data k) : Wall.input u v∈L ↔ u=v :=
    (p _ ⟨k,u,v,rfl⟩).trans (Wall.language _ _)
  have one (u : Inside.Data k) :
      ∃ j, Horizontal.positive P (Wall.input u u) j ∧
        (∀ r, Horizontal.stopped M (Wall.input u u) r ↔ r=j) ∧ j≤T (N k) := by
    let x := Wall.input u u
    obtain ⟨c,j,le,a,b,y,_⟩ := run x
    have size : x.length=N k := dimension u u
    have space : ∀ d, M.reaches (M.initCfg x) d → d.WithinDecisionSpace x.length (T (N k)) := by
      rw [← size];exact cert.1 x
    have sim := Multiple.simulation space a b
    have good : c.output.cells 1=Γ.one := y ((law u u).mpr rfl)
    refine ⟨j,?_,fun r => ?_,by rwa [size] at le⟩
    · exact sim.trans (by simp [good])
    · exact ⟨fun ⟨_,start,endAt⟩ => Horizontal.unique_time start a endAt b,fun e => e.symm ▸ ⟨_,a,b⟩⟩
  choose t pos real cap using one
  refine ⟨t,⟨pos,?_⟩,real,cap⟩
  intro u v j a
  obtain ⟨_,_,e⟩ := Multiple.local_step cert (N k) _ (dimension u v)
  by_contra neq
  have no : Wall.input u v∉L := mt (law _ _).mp neq
  rw [decide_eq_true no] at e
  exact Bool.false_ne_true (Tape.consistent a e)

def log (M : TM n) (s : ℕ) (t : Inside.Data k → ℕ)
    (i : Fin (Inside.cuts k)) (u : Inside.Data k) :=
  (Horizontal.reduced (history (Multiple.single M s) t i) u).flatMap (History.word M s)
def paid (M : TM n) (s : ℕ) (t : Inside.Data k → ℕ) (u : Inside.Data k) :=
  ∑ i, (log M s t i u).length

variable {t : Inside.Data k → ℕ}
theorem average (ok : Exact (Multiple.single M s) t) :
    2^(k^3)*(64*k^7) ≤ ∑ u, paid M s t u := by
  have each (i : Fin (Inside.cuts k)) :
      2^(k^3)*k^3 ≤ ∑ u, (log M s t i u).length := by
    have clean : Inside.Coding.independent (log M s t i) :=
      fun a b p => Horizontal.irreducible _ (Wall.sep ok i) a b
        (History.reflect (M:=M) (S:=s) p)
    have g := Inside.Coding.clean_rate _ clean (by decide) (Inside.population k)
    rw [Inside.population,←pow_mul,Nat.mul_comm (k^3)] at g
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g
  have b := sum_le_sum (s:=univ) fun i _ => each i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_comm] at b
  rw [show Inside.cuts k*(2^(k^3)*k^3)=2^(k^3)*(64*k^7) by unfold Inside.cuts;ring] at b
  exact b

theorem capped (M : TM n) (s : ℕ) (z : Letter M s) :
    (History.word M s z).length≤price M s := by
  rw [History.length]
  apply History.lean_price
  apply Nat.find_min' (exists_width M s z)
  obtain ⟨q,rfl⟩ := (Fintype.equivFin (Multiple.Frame M s)).surjective z
  exact ⟨q,by simp only [expand,back];rfl⟩

theorem bounded (M : TM n) (s : ℕ) (t : Inside.Data k → ℕ) (u : Inside.Data k) (h : t u≤s) :
    paid M s t u≤(Multiple.constant M+1)*(s*(s+1)) := by
  let P := Multiple.single M s
  have b := History.all_cuts (P:=P) (History.word M s) _ (Wall.once k)
    (history P t) (P.start (Wall.input u u)) (t u)
  have upper : ∑ j ∈ range (t u), (History.word M s
      (PNP.TriangleSimulation.orbit P.next (j+1) (P.start (Wall.input u u))).control).length
      ≤ ∑ _ ∈ range (t u), price M s := sum_le_sum fun _ _ => capped M s _
  rw [sum_const,card_range,smul_eq_mul] at upper
  exact b.trans (upper.trans ((Nat.mul_le_mul h (History.linear M s)).trans_eq (by ring)))

theorem positive_control :
    ∃ (n : ℕ) (M : TM n) (p : Polynomial ℕ),
      M.DecidesInTime Wall.control p.eval ∧ Outside.agrees Wall.control ∧
      ∀ k, let s := p.eval (N k); ∃ t : Inside.Data k → ℕ, Exact (Multiple.single M s) t ∧
        (∀ u j, Horizontal.stopped M (Wall.input u u) j ↔ j=t u) ∧
        (2^(k^3)*(64*k^7) ≤ ∑ u, paid M s t u) ∧
        (∀ u, paid M s t u≤(Multiple.constant M+1)*(s*(s+1))) ∧
        ∀ (i : Fin (Inside.cuts k)) (H : ℕ), (Volume.rare (log M s t i) H).card≤H := by
  obtain ⟨n,M,p,dec⟩ := mem_P_iff_decidesInTime_polynomial.mp Wall.fast
  refine ⟨n,M,p,dec,Outside.benchmark,fun k => ?_⟩
  obtain ⟨t,a,b,z⟩ := observed Outside.benchmark dec k
  exact ⟨t,a,b,average a,fun u => bounded _ _ _ _ (z u),fun _ _ => Volume.maximal _ _⟩

end
end Elevator.Benchmark
#print axioms Elevator.Benchmark.positive_control

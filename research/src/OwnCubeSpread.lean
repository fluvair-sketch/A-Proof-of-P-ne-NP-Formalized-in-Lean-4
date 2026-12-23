import OwnCubeActualBits
import OwnCubeBand
import OwnCubeMain

/-! One source over every sufficiently long even number of free
positions. A single polynomial-time selector under the common
hypothesis must satisfy both the menu bound and the per-execution
physical read bound. The menu counts all distinct outputs across
positive pages, not simultaneous storage. -/
namespace CoastlineQ.Own.Cube.Hull
open Complexity Complexity.TM
open KnotRoundTrip.Next
open PNP.Weaving (Supply)
open Band (Bits)
open scoped Classical
noncomputable section

variable {j k n m : ℕ} {A : TM j} {F : Bits → Bits}
local notation "P₀" => Twins.source

theorem bound (test : TestAt A (2*m)) (v : Bits) :
    (Band.group (holds A v) (2*m) []).card ≤ 4*2^m :=
  Band.bound _ _ (small test v)

theorem menu_bound (test : TestAt A (2*m)) (correct : Honest F) (pos : 0<m) :
    2^m ≤ 8*(menu A (2*m) F).card := cost test correct pos (bound test)

theorem pay_on_true (M : TM k) (success : Finds M F)
    (p : Bits) (valid : p∈Shore.Q) :
    ∃ f t, M.reachesIn t (M.initCfg p) f ∧ M.halted f ∧ f.output.HasOutput (F p) := by
  obtain ⟨_,t,f,a⟩ := success p valid
  exact ⟨f,t,a⟩

def Readout (A : TM j) (n : ℕ) (M : TM k) (F : Bits → Bits) :=
  ∀ w : Bits, w.length=n → Twins.parity w=false →
    let p := Cylinder.code A w
    Bare.Valid p (F p) ∧
    ∃ t f, M.reachesIn t (M.initCfg p) f ∧ M.halted f ∧ f.output.HasOutput (F p) ∧
      n≤((Finset.range n).filter (Seen M (Cylinder.desc A) (w++[true]) t)).card+2

theorem scan (test : TestAt A n) {M : TM k} (program : Finds M F) : Readout A n M F := by
  rintro w rfl bit
  have right := (test w rfl).2.mpr bit
  obtain ⟨v,t,f,r,h,out⟩ := program _ right
  exact ⟨v,t,f,r,h,out,information test bit program r h out⟩

theorem spread : ∃ L, ∀ m≥L,
    TestAt P₀ (2*m) ∧
    (∀ c : Bits, (Band.group (holds P₀ c) (2*m) []).card≤4*2^m) ∧
    (∀ F : Bits → Bits, Honest F → 2^m ≤ 8*(menu P₀ (2*m) F).card) ∧
    (∀ (k : ℕ) (M : TM k) (F : Bits → Bits), Finds M F → Readout P₀ (2*m) M F) ∧
    ∀ p, Cylinder.overhead P₀+2*m≤(Shore.page P₀ p).length → ¬Shore.real P₀ p := by
  obtain ⟨N,T⟩ := eventual
  obtain ⟨L,out⟩ := Twins.not_real
  refine ⟨N+L+1,fun m big => ?_⟩
  have test := T (2*m) (by omega)
  exact ⟨test,bound test,fun _ h => menu_bound test h (by omega),fun _ _ _ h => scan test h,
    fun p high => out p (by omega)⟩

theorem together (s : Supply) :
    ∃ (m : Machines) (a : Algorithm) (L : ℕ), a.fn=m.principal ∧
    (∀ n≥100*m.J, ∃ (x : Qualified m.A) (b : Port.Board (3*n)) (y : Bits),
      Scale s m n x b y) ∧
    ∀ n≥L, 2^n ≤ 8*(menu P₀ (2*n) m.principal).card ∧ Readout P₀ (2*n) a.M m.principal := by
  obtain ⟨m,many⟩ := Cube.main s
  obtain ⟨a,eq⟩ := install_fn m.fp
  obtain ⟨L,all⟩ := spread
  have h : Honest m.principal := fun p yes => (m.selects p).2.mp yes
  have run : a.M.ComputesInTime m.principal a.time := eq ▸ a.run
  refine ⟨m,a,L,eq,many,fun n high => ?_⟩
  obtain ⟨_,_,size,seen,_⟩ := all n high
  exact ⟨size _ h,seen _ _ _ (finds h run)⟩

end
end CoastlineQ.Own.Cube.Hull
#print axioms CoastlineQ.Own.Cube.Hull.spread
#print axioms CoastlineQ.Own.Cube.Hull.together

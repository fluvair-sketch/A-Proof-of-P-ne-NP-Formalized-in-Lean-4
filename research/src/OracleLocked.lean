import OracleTrace

/-! A replay statement on literal configurations. The same
polynomial clock, program, complete path, oracle query and output
are valid for every oracle giving the same bit at the one address. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section

variable {n : ℕ} {M : TM n} {A B : BooleanOracle} {x v : W} {t : ℕ}
    {y : OracleCfg n (printer M).Q} {u : List (OracleCfg n (printer M).Q)}

def bitOK (w : W) (b : Bool) (A : BooleanOracle) := A w=b

theorem reads_query {a : Cfg n M.Q} (p : M.reachesIn t (M.initCfg x) a)
    (h : M.halted a) (o : a.output.HasOutput v)
    (r : Track (printer M) A ((printer M).initCfg x) y u)
    (d : (printer M).halted y) (m : y.output.cells 1=Γ.ofBool (A v)) :
    writes (printer M) u=[v] := by
  have used : v∈writes (printer M) u := by
    by_contra z
    let C : BooleanOracle := fun w => if w=v then !(A w) else A w
    have same (w) (e : w∈writes (printer M) u) : C w=A w :=
      ite_eq_right (show w≠v from fun a => z (a ▸ e))
    have s := path (repeat_run r same)
    obtain ⟨_,_,b,l,k,q⟩ := finished M C p h o
    have eq : y=b := unique_halt s l d k
    rw [←eq,m] at q
    simp only [C,ite_true] at q
    cases e : A v <;> rw [e] at q <;> contradiction
  have bound := (once M r).1
  generalize writes (printer M) u=w at *
  rcases w with _|⟨i,_|⟨j,t⟩⟩
  · exact (List.not_mem_nil used).elim
  · simp only [List.mem_singleton] at used;rw [used]
  simp at bound

theorem common_track {a : Cfg n M.Q} (p : M.reachesIn t (M.initCfg x) a)
    (h : M.halted a) (o : a.output.HasOutput v) (b : Bool) :
    ∃ (u : List (OracleCfg n (printer M).Q)) (y : OracleCfg n (printer M).Q), u.length≤3*t+4 ∧ writes (printer M) u=[v] ∧
      (printer M).halted y ∧ y.output.cells 1=Γ.ofBool b ∧
      ∀ C : BooleanOracle, C v=b → Track (printer M) C ((printer M).initCfg x) y u := by
  let U : BooleanOracle := fun _ => b
  obtain ⟨s,d,y,r,z,m⟩ := finished M U p h o
  obtain ⟨u,T,e⟩ := record r
  have k := reads_query p h o T z m
  refine ⟨u,y,e.trans_le d,k,z,m,fun C l => repeat_run T ?_⟩
  intro w f
  rw [k,List.mem_singleton] at f;rw [f];exact l

def sameTrace (A B : BooleanOracle) (L : Language) (f : W → W) :=
  ∃ n d, ∃ N : OracleTM n, ∃ T : ℕ → ℕ, BigO T (· ^ (d:ℕ)) ∧
    N.DecidesInTime A L T ∧ N.DecidesInTime B L T ∧
    ∀ x : W, ∃ (u : List (OracleCfg n N.Q)) (y : OracleCfg n N.Q),
      u.length≤T x.length ∧ writes N u=[f x] ∧ N.halted y ∧
      y.output.cells 1=Γ.ofBool (decide (x∈L)) ∧
      Track N A (N.initCfg x) y u ∧ Track N B (N.initCfg x) y u

theorem shared {L : Language} {f : W → W} (p : f∈FP)
    (a : ∀ x, A (f x)=true ↔ x∈L) (b : ∀ x, B (f x)=true ↔ x∈L) :
    sameTrace A B L f := by
  obtain ⟨_,r,N,T,h,v⟩ := p
  obtain ⟨d,_,t⟩ := PNP.ClockBridge.shifted_clock v
  have tb : PolyBound T := ((PolyBound.id.add (PolyBound.const 2)).pow d).mono t
  obtain ⟨k,g⟩ := (((PolyBound.const 3).mul tb).add (PolyBound.const 4)).bigO
  have l : use A f=L := Set.ext a
  have m : use B f=L := Set.ext b
  refine ⟨r,k,printer N,_,g,l ▸ decides N A h,m ▸ decides N B h,fun x => ?_⟩
  obtain ⟨y,s,e,w,j,c⟩ := h x
  obtain ⟨u,z,le,read,hlt,out,agree⟩ := common_track w j c (decide (x∈L))
  refine ⟨u,z,le.trans ?_,read,hlt,out,agree A ?_,agree B ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 e) 4
  · exact Bool.eq_iff_iff.mpr ((a x).trans decide_eq_true_iff.symm)
  exact Bool.eq_iff_iff.mpr ((b x).trans decide_eq_true_iff.symm)

end
end KnotRoundTrip.Next.OracleControl

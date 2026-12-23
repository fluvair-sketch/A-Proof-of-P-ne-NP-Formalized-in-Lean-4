import OracleFill

/-! There is a fixed existential oracle question whose input is
only a length. A bounded computation at one input has a small set
of queried words, even with unrestricted adaptive queries and the
entire old oracle. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open OracleCompile (Code Job)
variable {r k : ℕ}

def calls (C : Code r k) (A : BooleanOracle) : ℕ → OracleCfg r (Fin k) → Finset W
  | 0,_ => ∅
  | t+1,x => insert x.query.oracleQuery
      (calls C A t (C.advance x (A x.query.oracleQuery)))

theorem calls_small (C : Code r k) (A : BooleanOracle) (t : ℕ) (x : OracleCfg r (Fin k)) :
    (calls C A t x).card≤t := by
  induction t generalizing x with
  | zero => simp [calls]
  | succ t ih =>
    rw [calls]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

theorem reliable {A B : BooleanOracle} (C : Code r k) (t : ℕ) (x : OracleCfg r (Fin k))
    (h : ∀ w∈calls C A t x, A w=B w) : tick C A t x=tick C B t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [calls] at h
    rw [tick,tick,←h _ (Finset.mem_insert_self _ _)]
    exact ih _ (fun w p => h w (Finset.mem_insert_of_mem p))

def changes (A : BooleanOracle) (n : ℕ) :=
  ∃ v : W, v.length=n ∧ A (true::v)=true
def probe (A : BooleanOracle) : Language := {x | changes A x.length}

theorem witness (A : BooleanOracle) : probe A∈nondet A := by
  let V : Language := {w | A (true::w)=true}
  obtain ⟨d,b⟩ := (PolyBound.id.add (PolyBound.const 6)).bigO
  have p : V∈det A :=
    ⟨0,d,OracleWitness.machine [true],_,b,OracleWitness.decides _ _⟩
  refine ⟨V,p,pairSnd,pairSnd_mem_FP,Polynomial.X,Polynomial.X,fun x => ?_⟩
  simp only [probe,changes,Set.mem_ofPred_eq,Polynomial.eval_X,pairSnd_pair,V]
  exact exists_congr fun w => ⟨fun h => ⟨h.1.ge,h.1.le,h.2⟩,
    fun h => ⟨le_antisymm h.2.1 h.1,h.2.2⟩⟩

theorem fresh (n : ℕ) (S : Finset W) (h : S.card<2^n) :
    ∃ v : W, v.length=n ∧ (true::v)∉S := by
  let f := fun a : Fin n → Bool => true::List.ofFn a
  have u : Function.Injective f := fun a b e => List.ofFn_injective (List.cons.inj e).2
  by_contra! e
  have sub : Finset.univ.image f ⊆ S := by
    intro x v
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp v
    exact e _ List.length_ofFn
  have r := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ u,Finset.card_univ] at r
  exact h.not_ge (by simpa using r)

/-- Adapt the elementary power-of-two estimate from OracleDiagonal
to an arbitrary Job clock. -/
theorem beyond (j : Job) (m : ℕ) : ∃ n>m, time j n < 2^n := by
  let c := j.coeff
  let d := j.exponent
  let k := m+c+d+6
  have bound (i : ℕ) (p : 6≤ i) : (i+1)*(i+1)≤2^i := by
    have grow (j : ℕ) (q : 6 ≤ j) (ih : (j+1)*(j+1) ≤ 2^j) :
        (j+1+1)*(j+1+1) ≤ 2^(j+1) := by
      rw [Nat.pow_succ 2 j]
      apply le_trans _ (Nat.mul_le_mul_right 2 ih)
      have f : 2*2≤j*j := Nat.mul_le_mul (by omega) (by omega)
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    induction p with
    | refl => decide
    | @step j large ih => exact grow j large ih
  have u : c+(k+1)*d≤(k+1)*(d+1) := by rw [Nat.mul_succ];unfold k;omega
  have v : c+(k+1)*d<2^k := lt_of_lt_of_le (lt_of_le_of_lt u
    (Nat.mul_lt_mul_of_pos_left (by unfold k;omega) (Nat.succ_pos _))) (bound k (by unfold k;omega))
  have w : 2^k+1≤(2:ℕ)^(k+1) := by rw [Nat.pow_succ 2 k];omega
  refine ⟨2^k,(show m≤k by unfold k;omega).trans_lt Nat.lt_two_pow_self,?_⟩
  calc
    _ ≤ 2^c * (2^(k+1))^d := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left w d)
    _ = 2^(c+(k+1)*d) := by rw [Nat.pow_add 2 c ((k+1)*d),Nat.pow_mul]
    _ < 2^(2^k) := Nat.pow_lt_pow_right (by decide) v

end
end KnotRoundTrip.Next.OracleControl

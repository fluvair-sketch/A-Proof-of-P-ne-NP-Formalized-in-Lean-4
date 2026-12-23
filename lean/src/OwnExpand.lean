import OwnExpandFeed

/-! A short machine can decide the expanded packet in exact time
at each original length. The exponent is chosen before the
expansion divisor. The multiplicative constant also works for all c. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

variable {j : ℕ}

def machine (c : ℕ) (A : TM j) :=
  Reset.normalize (seqTM (prepare c j) (feed A))

def time (c : ℕ) (S : ℕ → ℕ) (n : ℕ) :=
  duration c n+1+(S (2*n+2+2^(n/c))+1)+1+2

theorem run (c : ℕ) (hc : 0<c) (A : TM j) (x : List Bool)
    {t : ℕ} {f : Cfg j A.Q} (r : A.reachesIn t (A.initCfg (page c x)) f) (h : A.halted f) :
    ∃ z, (machine c A).reachesIn (duration c x.length+1+(t+1)+1+2)
      ((machine c A).initCfg x) z ∧ (machine c A).halted z ∧ z.input.head=1 ∧
      z.output.cells=f.output.cells := by
  let M := seqTM (prepare c j) (feed A)
  obtain ⟨u,pr,done,load⟩ := ready_run c j x hc
  obtain ⟨v,steps,stop,inp,out⟩ := replay A x (Loaded.edge j load) r h
  let b := phase2Wrap (prepare c j) (feed A) v
  have path : M.reachesIn (duration c x.length+1+(t+1)) (M.initCfg x) b :=
    seqTM_reachesIn_of_reachesIn (prepare c j) (feed A) pr done steps
  have atOne : b.input.head=1 := (congrArg Tape.head inp).trans rfl
  have halt : b.state=M.qhalt := (phase2Wrap_halted_iff _ _ v).mpr stop
  obtain ⟨hi,_,ho⟩ := reachesIn_startInvariant path (Tape.StartInvariant.init_ofBool x)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  have same := transitionInput_eq_self (hi.read_ne_start atOne.ge)
  obtain ⟨y,q,ret,cells⟩ := Reset.travel 1 (transitionInput b.input)
    (fun i => transitionTape (b.work i)) (transitionTape b.output)
    (hi.move _) (ho.writeAndMove _ _) (by rw [same,atOne])
  let z := phase2Wrap M (Reset.rewind (3+j)) y
  have full : (machine c A).reachesIn (duration c x.length+1+(t+1)+1+2)
      ((machine c A).initCfg x) z :=
    seqTM_reachesIn_of_reachesIn M (Reset.rewind (3+j)) path halt q
  have last : (machine c A).halted z := (phase2Wrap_halted_iff _ _ y).mpr ret
  exact ⟨z,full,last,Pace.marked_head _ (Reset.clean M) full last,
    cells.trans ((transitionTape_cells _ ho.2).trans (congrArg Tape.cells out))⟩

theorem exact_time (c : ℕ) (hc : 0<c) {L : Language} {A : TM j} {S : ℕ → ℕ}
    (h : Pace.Exact L A S) :
    Pace.Exact {x | page c x∈L} (machine c A) (time c S) := by
  intro x
  obtain ⟨f,r,b,_,yes,no⟩ := h (page c x)
  obtain ⟨z,path,stop,head,out⟩ := run c hc A x r b
  rw [size] at path
  exact ⟨z,path,stop,head,fun e => by rw [out]; exact yes e,fun e => by rw [out];exact no e⟩

theorem estimate {S : ℕ → ℕ} {D e : ℕ} (h : ∀ n, S n≤D*(n+1)^e) (c n : ℕ) :
    time c S n≤(D*3^e+12)*(n+2)^(e+1)*2^((e+1)*(n/c)) := by
  let d := 2^(n/c)
  let z := (n+2)*d
  have p : 0<d := Nat.two_pow_pos _
  have a : n+2≤z := Nat.le_mul_of_pos_right _ p
  have b : d≤z := Nat.le_mul_of_pos_left _ (by omega)
  have growth : z≤z^(e+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have cost : S (2*n+2+d)≤D*3^e*z^(e+1) := by
    apply (h _).trans
    have bound : (2*n+2+d+1)^e≤(3*z)^e := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at bound
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _
      (bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ e))))
  have u := Nat.div_le_self n c
  have sum : time c S n≤(D*3^e+12)*z^(e+1) := by
    rw [Nat.add_mul]
    change 5*n+n/c+3*d+6+1+(S (2*n+2+d)+1)+1+2≤_
    omega
  rw [show z^(e+1)=(n+2)^(e+1)*2^((e+1)*(n/c)) by
    unfold z d
    rw [mul_pow,←pow_mul,Nat.mul_comm (n/c)],←Nat.mul_assoc] at sum
  exact sum

/-- The constants are uniform in the divisor, and every input
of each length incurs exactly the same number of source steps. -/
theorem uniform {L : Language} (p : L∈Complexity.P) :
    ∃ K B : ℕ, 0<K ∧ 1≤B ∧ ∀ c : ℕ, 0<c →
      ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ),
        (∀ n, T n≤B*(n+2)^K*2^(K*(n/c))) ∧
        Reset.marked A ∧ Pace.Exact {x | page c x∈L} A T := by
  obtain ⟨j,A,S,a,poly,_,ok⟩ := Pace.marked p
  have price : PolyBound S := Complexity.BigO.pow_polynomial_bound poly
  obtain ⟨D,e,h⟩ := price.exists_mul_pow_bound
  exact ⟨e+1,D*3^e+12,Nat.succ_pos _,by omega,fun c hc =>
    ⟨_,machine c A,time c S,estimate h c,Reset.clean _,exact_time c hc ok⟩⟩

theorem expand {L : Language} (p : L∈Complexity.P) :
    ∃ K : ℕ, 0<K ∧ ∀ c : ℕ, 0<c →
      ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (B : ℕ), 1≤B ∧
        (∀ n, T n≤B*(n+2)^K*2^(K*(n/c))) ∧
        Reset.marked A ∧ Pace.Exact {x | page c x∈L} A T := by
  obtain ⟨K,B,g,b,h⟩ := uniform p
  refine ⟨K,g,fun c hc => ?_⟩
  obtain ⟨j,A,T,s,r,f⟩ := h c hc
  exact ⟨j,A,T,B,b,s,r,f⟩

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.run
#print axioms CoastlineQ.Own.Expand.uniform
#print axioms CoastlineQ.Own.Expand.expand

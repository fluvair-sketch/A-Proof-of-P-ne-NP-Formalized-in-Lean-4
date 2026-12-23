import OwnPaceWait
import Complexitylib.Asymptotics.PolyBound

/-! Equal length, equal running time for the whole deterministic
decision. The unary setup is executed on masked input but the
decision is run on the original cells from the original markers. -/
namespace CoastlineQ.Own.Pace
open Complexity Complexity.TM
open scoped Classical
noncomputable section
variable {j : ℕ} {x : List Bool} {g s t : ℕ}

theorem Load.edge {w : Work j} {i o : Tape} (l : Load j x g w i o) :
    Load j x g (fun r => transitionTape (w r)) (transitionInput i) (transitionTape o) := by
  constructor
  · rw [l.input]
    exact transitionInput_eq_self (Tape.init_ofBool_move_right_read_ne_start x)
  · rw [l.output]
    exact transitionTape_eq_self (by decide)
  · rw [l.clock]
    exact transitionTape_eq_self (meter_start g)
  intro r
  rw [l.empty]
  exact transitionTape_eq_self (by decide)

def timed (A : TM j) (C : TM 8) := Reset.normalize (seqTM (producer C j) (play A))

theorem assemble (A : TM j) (C : TM 8) (norm : Reset.marked A)
    {u : Cfg (9+j) (producer C j).Q} {f : Cfg j A.Q}
    (p : (producer C j).reachesIn s ((producer C j).initCfg x) u) (h : (producer C j).halted u)
    (l : Load j x g u.work u.input u.output)
    (r : A.reachesIn t (A.initCfg x) f) (endA : A.halted f) :
    ∃ z, (timed A C).reachesIn (s+1+(max t g+2)+1+2) ((timed A C).initCfg x) z ∧
      (timed A C).halted z ∧ z.input.head=1 ∧ z.output.cells=f.output.cells := by
  let M := seqTM (producer C j) (play A)
  obtain ⟨v,run,halt,inp,out⟩ := replay A l.edge norm r endA
  let b := phase2Wrap (producer C j) (play A) v
  have a : M.reachesIn (s+1+(max t g+2)) (M.initCfg x) b :=
    seqTM_reachesIn_of_reachesIn (producer C j) (play A) p h run
  have hit : b.input.head=1 :=
    (congrArg Tape.head inp).trans (marked_head A norm r endA)
  have stop : b.state=M.qhalt := (phase2Wrap_halted_iff _ _ v).mpr halt
  obtain ⟨hi,_,ho⟩ := reachesIn_startInvariant a (Tape.StartInvariant.init_ofBool x)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  have same := transitionInput_eq_self (hi.read_ne_start hit.ge)
  obtain ⟨y,q,done,cells⟩ := Reset.travel 1 (transitionInput b.input)
    (fun i => transitionTape (b.work i)) (transitionTape b.output)
    (hi.move _) (ho.writeAndMove _ _) (by rw [same,hit])
  let z := phase2Wrap M (Reset.rewind (9+j)) y
  have full : (timed A C).reachesIn (s+1+(max t g+2)+1+2) ((timed A C).initCfg x) z :=
    seqTM_reachesIn_of_reachesIn M (Reset.rewind (9+j)) a stop q
  have last : (timed A C).halted z := (phase2Wrap_halted_iff _ _ y).mpr done
  exact ⟨z,full,last,marked_head _ (Reset.clean M) full last,
    cells.trans ((transitionTape_cells _ ho.2).trans out)⟩

/-- A single power suffices at every positive length. At length
zero the unique input has its own fixed time, with no truncation. -/
theorem dominate {U : ℕ → ℕ} (p : PolyBound U) :
    ∃ b, 1≤b ∧ ∀ n, 0<n → U n≤(n+1)^b := by
  obtain ⟨D,a,l⟩ := p.exists_mul_pow_bound
  refine ⟨a+(D+1),by omega,fun n pos => ?_⟩
  have c : D≤(n+1)^(D+1) :=
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=D))).trans
      ((Nat.pow_le_pow_left (by omega : 2≤n+1) D).trans
        (Nat.pow_le_pow_right (by omega : 0<n+1) (Nat.le_succ D)))
  rw [pow_add,Nat.mul_comm]
  exact (l n).trans (Nat.mul_le_mul_right _ c)

def Exact (L : Language) (A : TM j) (T : ℕ → ℕ) :=
  ∀ x, ∃ f, A.reachesIn (T x.length) (A.initCfg x) f ∧ A.halted f ∧ f.input.head=1 ∧
    (x∈L → f.output.cells 1=Γ.one) ∧ (x∉L → f.output.cells 1=Γ.zero)

theorem marked {L : Language} (p : L∈Complexity.P) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (a : ℕ),
      BigO T (·^a) ∧ Reset.marked A ∧ Exact L A T := by
  obtain ⟨a,j,B,U,dec,speed⟩ := Set.mem_iUnion.mp p
  let A := Reset.normalize B
  have norm := Reset.clean B
  have decideA := Reset.decision B dec
  have poly : PolyBound U := Complexity.BigO.pow_polynomial_bound speed
  obtain ⟨b,pos,fast⟩ := dominate (((PolyBound.const 2).mul poly).add (PolyBound.const 3))
  let G (n : ℕ) := (n+1)^b
  obtain ⟨C,D,clock⟩ := clockConstructible_pow b pos
  choose setup fees prepareAt using prepare C j (D:=D) (g:=G) clock
  choose result time le path done yes no using decideA
  let first (n : ℕ) := if n=0 then time [] else 0
  let T (n : ℕ) := setup n+1+(max (first n) (G n)+2)+1+2
  have pn := PolyBound.const 1
  have pg : PolyBound G := (PolyBound.id.add pn).pow b
  have pc : PolyBound setup :=
    (pn.add ((PolyBound.const D).mul ((pg.add PolyBound.id).add pn))).mono fees
  have pf : PolyBound first := (PolyBound.const (time [])).mono (by
    intro n; unfold first; split <;> omega)
  have pt : PolyBound T := (((pc.add pn).add ((pf.max pg).add (PolyBound.const 2))).add
    pn).add (PolyBound.const 2)
  obtain ⟨e,upper⟩ := pt.bigO
  refine ⟨9+j,timed A C,T,e,upper,Reset.clean _,fun x => ?_⟩
  obtain ⟨u,r,h,l⟩ := prepareAt x.length x rfl
  obtain ⟨z,f,halt,head,cells⟩ := assemble A C norm r h l (path x) (done x)
  have eq : max (time x) (G x.length)=max (first x.length) (G x.length) := by
    by_cases empty : x.length=0
    · rw [List.length_eq_zero_iff.mp empty]
      rfl
    have bound : time x≤G x.length := (le x).trans (fast x.length (by omega))
    unfold first
    rw [max_eq_right bound,ite_eq_right empty,Nat.zero_max]
  rw [eq] at f
  exact ⟨z,f,halt,head,fun h => by rw [cells,yes x h],fun h => by rw [cells,no x h]⟩

theorem equal_time {L : Language} (p : L∈Complexity.P) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (a : ℕ),
      BigO T (·^a) ∧ A.qstart≠A.qhalt ∧
      ∀ x, ∃ f, A.reachesIn (T x.length) (A.initCfg x) f ∧ A.halted f ∧ f.input.head=1 ∧
        (x∈L → f.output.cells 1=Γ.one) ∧ (x∉L → f.output.cells 1=Γ.zero) := by
  obtain ⟨j,A,T,a,b,m,h⟩ := marked p
  exact ⟨j,A,T,a,b,m.1,h⟩

end
end CoastlineQ.Own.Pace
#print axioms CoastlineQ.Own.Pace.assemble
#print axioms CoastlineQ.Own.Pace.marked
#print axioms CoastlineQ.Own.Pace.equal_time

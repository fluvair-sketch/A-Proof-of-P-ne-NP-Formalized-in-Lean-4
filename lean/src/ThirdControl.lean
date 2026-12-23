import ThirdCoast

/-! A single polynomial-time machine, chosen before the checker,
packet and code. On every NO packet it answers all four designated
boards correctly for every short code. It really crosses the joint
cut and retains the bit it has paid for. It is not a total solver for
the K15 language. -/
namespace CoastlineQ.Cross
open Complexity Elevator Elevator.Third
open scoped Classical
noncomputable section

def firstBit (x : Bits) := Circuit.atBit x 632
def nearBit (x : Bits) := Circuit.atBit x (x.length-32)
def rule : Language := {x | ¬(firstBit x=true ∧ Tail.lastBit x=true ∧ nearBit x=true)}

theorem rule_fast : rule∈P := by
  have a : FPPred (fun x => firstBit x=true) := FPPred.getBit id_mem_FP (UnaryFn.const 632)
  have b : FPPred (fun x => Tail.lastBit x=true) :=
    FPPred.getBit id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.const 64))
  have c : FPPred (fun x => nearBit x=true) :=
    FPPred.getBit id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.const 32))
  exact (a.and (b.and c)).not.mem_P

theorem at_index (x : Bits) (i : ℕ) :
    Circuit.atBit x i=true ↔ tape x (i+1)=Γ.one := by
  rw [Circuit.atBit,Third.tape,Tape.init_cells_succ,List.getElem?_map]
  cases x[i]? with
  | none => decide
  | some a => cases a <;> decide

theorem near (x : Bits) (f : SAT.CNF) (l : x.length=(Tail.base f).length) :
    nearBit x=true ↔ tape x (Wide.port f)=Γ.one := by
  have k := (Wide.clock f).2
  rw [nearBit,at_index,show x.length-32+1=Wide.port f by omega]

theorem outputs (f : SAT.CNF) :
    Tail.base f∉rule ∧ Tail.earlierBoard f∈rule ∧ Tail.other f∈rule ∧ Wide.word f 5∈rule := by
  refine ⟨fun bad => bad ⟨(at_index _ _).mpr (bit633 true f),
    Classical.byContradiction (Tail.bits f).1,(near _ _ rfl).mpr (Wide.edge f).2.1⟩,
    fun bad => ?_,fun bad => (Tail.bits f).2 bad.2.1,fun bad => ?_⟩
  · have a := (at_index _ 632).mp bad.1
    exact (by decide : Γ.zero≠Γ.one) ((bit633 false f).symm.trans a)
  · have a := (near _ f (Wide.other_length f)).mp bad.2.2
    exact (by decide : Γ.zero≠Γ.one) ((Wide.edge f).2.2.symm.trans a)

def four (f : SAT.CNF) (x : Bits) :=
  x=Tail.base f ∨ x=Tail.earlierBoard f ∨ x=Tail.other f ∨ x=Wide.word f 5

theorem agreement (f : SAT.CNF) :
    (∀ x, four f x → (x∈rule ↔ x∈Circuit.closed)) ↔ f.Satisfiable := by
  obtain ⟨a,b,c,d⟩ := outputs f
  constructor
  · intro right
    by_contra no
    exact a ((right _ (.inl rfl)).mpr ((Screen.language _ _).mpr fun t => no t.2))
  · rintro sat x (rfl|rfl|rfl|rfl)
    · exact iff_of_false a (Tail.closed_no sat)
    · exact iff_of_true b ((Screen.language _ _).mpr (by simp))
    · exact iff_of_true c (Tail.yes f)
    · exact iff_of_true d (Wide.positive f).2

def paid {n : ℕ} (D : TM n) (f : SAT.CNF) :=
  let x := Tail.base f
  let r := Wide.port f
  clears (Cache.machine D) f r ∧
    ((run (Cache.machine D) x (r+1)).work (Fin.last n)).cells r=Γ.one ∧
    ((run (Cache.machine D) x (2*x.length+4)).work (Fin.last n)).cells r=Γ.one ∧
    ((run (Cache.machine D) (Wide.word f 5) (2*x.length+4)).work (Fin.last n)).cells r=Γ.zero ∧
    ∀ y, four f y → Verdict (Cache.machine D) y (decide (y∈Circuit.closed))

theorem earns {n : ℕ} {D : TM n} {T : ℕ → ℕ}
    (ok : D.DecidesInTime rule T) (f : SAT.CNF) : paid D f ↔ f.Satisfiable := by
  have hit := Wide.cacheEvent D f
  have s := Wide.status hit.1
  constructor
  · exact fun e => s.1.mp e.1.2.1
  · intro sat
    have le : Wide.port f≤(Tail.base f).length := by rw [(Wide.clock f).2.1];omega
    obtain ⟨_,_,t,u⟩ := Cache.first D _ le
    have v := Cache.retained D (Wide.word f 5) (Wide.port f)
    rw [Wide.other_length] at v
    refine ⟨⟨hit,s.1.mpr sat,s.2.1⟩,t.trans (Wide.edge f).2.1,u.trans (Wide.edge f).2.1,
      v.trans (Wide.edge f).2.2,fun y q => ?_⟩
    exact Tail.outcome (History.correct_of_time (Cache.preserves D ok))
      (((agreement f).mpr sat y q).trans decide_eq_true_iff.symm)

/-- Same machine and polynomial for all NO packets, simultaneously
over all short candidates. On every YES packet the very same machine
errs for some candidate; the bad candidate passes every row. -/
theorem universal_control :
    ∃ (n : ℕ) (D : TM n) (P₀ : Polynomial ℕ),
      (Cache.machine D).DecidesInTime rule P₀.eval ∧
      ∀ (bad : Language) (q : Polynomial ℕ) (f : Bits → Bits),
        CorrectReduction bad q f → ∀ p : Bits,
        (¬Target bad q p ↔ ∀ c : Bits, c.length≤p.length^3 → paid D (panel f p c)) ∧
        (Target bad q p ↔ ∃ c : Bits, c.length≤p.length^3 ∧
          board f p c∈Circuit.closed ∧ board f p c∉rule) := by
  obtain ⟨n,D,t,ok⟩ := mem_P_iff_decidesInTime_polynomial.mp rule_fast
  refine ⟨n,D,Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + t,?_,fun bad q f h p => ?_⟩
  · simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] using
      Cache.preserves D ok
  · constructor
    · exact ⟨fun no c l => (earns ok _).mpr ((h p c).mpr fun pass => no ⟨c,l,pass⟩),
        fun k ⟨c,l,pass⟩ => (h p c).mp ((earns ok _).mp (k c l)) pass⟩
    · constructor
      · rintro ⟨c,l,hc⟩
        exact ⟨c,l,(exact_row h p c).2.2.2.2.1.mpr hc,(outputs _).1⟩
      · rintro ⟨c,l,yes,_⟩
        exact ⟨c,l,(exact_row h p c).2.2.2.2.1.mp yes⟩

end
end CoastlineQ.Cross
#print axioms CoastlineQ.Cross.rule_fast
#print axioms CoastlineQ.Cross.earns
#print axioms CoastlineQ.Cross.universal_control

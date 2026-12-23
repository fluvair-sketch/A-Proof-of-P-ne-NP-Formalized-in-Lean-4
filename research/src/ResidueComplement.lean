import ResidueCompact

/-! A query to the Boolean complement can be implemented by
interchanging the two finite-control successors of a query.
This does not change the ordinary transitions or their cost. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

variable {m : ℕ} (M : OracleTM m)
def flip (A : BooleanOracle) : BooleanOracle := fun x => !A x
def reverse : OracleTM m := {M with queryTransition:=fun q => (M.queryTransition q).map Prod.swap}

theorem step_eq (A : BooleanOracle) (z : OracleCfg m M.Q) :
    (reverse M).step A z=M.step (flip A) z := by
  simp only [OracleTM.step,reverse,flip]
  cases M.queryTransition z.state with
  | none => rfl
  | some p =>
    cases p
    by_cases e : A z.query.oracleQuery=true
    · simp [e]
    simp [Bool.eq_false_iff.mpr e]

theorem physical {t : ℕ} {u v : OracleCfg m M.Q} (q : M.reachesIn (flip A) t u v) :
    (reverse M).reachesIn A t u v := by
  induction q with
  | zero => exact .zero
  | step s _ ih => exact .step ((step_eq M _ _).trans s) ih

theorem implement {L : Language} (u : L∈det (flip A)) : L∈det A := by
  obtain ⟨m,k,F,T,t,v⟩ := u
  refine ⟨m,k,reverse F,T,t,fun w => ?_⟩
  obtain ⟨c,r,h,l,a,o⟩ := v w
  exact ⟨c,r,h,physical F l,a,o⟩

theorem negate {L : Language} (p : L∈reducible A) : Lᶜ∈det A := by
  obtain ⟨f,m,v⟩ := p
  apply implement
  apply OracleControl.join _ m
  intro x
  rw [flip,Bool.not_eq_true',←Bool.not_eq_true,v]
  rfl

theorem codes (A : BooleanOracle) (m : ℕ) :
    {x | count A x % m ≠ 0}∈modClass m A := by
  let V : Language := {v | A (true::false::v)=true}
  have r : V∈det A := OracleControl.join _ (Cobham.appendFn_mem_FP
      (constFn_mem_FP [true,false]) id_mem_FP) (fun _ => Iff.rfl)
  let p := 4*Polynomial.X (R:=ℕ)
  refine ⟨V,r,id,id_mem_FP,p,p,fun x => ?_⟩
  have e : choices p p x=Expo.widthSet (4*x.length) := by
    ext v
    rw [choose,Expo.mem]
    simp [p];omega
  have g : count A x=total p p x (fun v => id (pair x v)∈V) := by
    have g (t : W → Prop) (d : DecidablePred t) :
        (@Finset.filter W t d (Expo.widthSet (4*x.length))).card=total p p x t := by
      rw [total,e,Subsingleton.elim d (fun v => Classical.propDecidable (t v))]
    exact g (fun v => openCell A x v=true) _
  exact not_congr (congrArg (fun z => z%m) g ▸ Iff.rfl)

def coloured (A : BooleanOracle) := {x : W | B2.coloured (B2.exp
    (Turns.weave (4*x.length) (openCell A x)))}
def supported (A : BooleanOracle) := {x : W | 0<count A x}
theorem rule (A : BooleanOracle) (x : W) :
    x∈coloured A ↔ count A x%3=0 := by
  simp only [coloured,Set.mem_ofPred_eq,B2.fox_test,(Turns.populations _ _).2]
  change 2*(count A x:ℤ)%3=0 ↔ _
  omega

theorem tasks (U B : BooleanOracle) :
    let A := close U B
    language A∈modClass 2 A ∧ coloured A∈det A ∧ supported A∈det A := by
  let A := close U B
  obtain ⟨l,t,r⟩ := collapse U B
  have f : language A={x | count A x%2≠0} := by
    ext z;simp only [language,odd,Set.mem_ofPred_eq,decide_eq_true_eq];omega
  have g : coloured A={x | count A x%3≠0}ᶜ := by
    ext x;rw [rule];simp
  have e : supported A={x | count A x%0≠0} := by
    ext x;simp [supported,Nat.pos_iff_ne_zero]
  have d : {x | count A x%3≠0}∈reducible A := by
    rw [←r,t];exact codes _ _
  exact ⟨f.symm ▸ codes A 2,g.symm ▸ negate d,e.symm ▸
    (show {x | count A x%0≠0}∈det A by rw [l,←existential];exact codes _ _)⟩

end
end KnotRoundTrip.Next.Residue

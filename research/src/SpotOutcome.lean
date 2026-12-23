import SpotReceipts

/-! Same-input endpoint, including the actual K15 cut, marked receipt,
physical clock, numerical accounts, original precision threshold,
and the continuous maps. Neither the collapse hypothesis nor a finite
lookup is needed on the designated unbounded control family. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Thread (best Built Public)
open Positive.Lap (RunsOn ledger precision fullPrice)
open Shores (payload)
open Chambers.Geo (cube Space)
open scoped Classical
noncomputable section

structure Test (g : W → W) (z a : W) : Prop where
  top : best (exactTask z) a
  proof : ThreeSAT.Witness (exactTask z) (payload a)
  gate : ¬∃ v, k15 (payload a) v
  other_gate : ¬∃ v, k15 (turn true (payload a)) v
  section_gate : ∃ v, k15 (answerWord z) v
  hole : Shores.hole (g (exactTask z)) a
  charged : ∃! y, exceptional true z y
  clear : ∀ y∈cube (expand z), IsPathConnected (flat z y)
  blocked : ¬∃ F, extendsCode true z F
  equal : charges Positive.self (exactTask z)=charges Positive.self (text z)
  alternate : ThreeSAT.Witness (text z) (turn true (payload a))
  unchanged : forget z (turn true (payload a))=forget z (payload a)

theorem inspect {g : W → W} (b : ∀ x, Built x (g x))
    {z a : W} (e : on z) (t : best (exactTask z) a) : Test g z a := by
  have h := (NameSwap.yes _).mpr ⟨_,e.2.2⟩
  have r : ThreeSAT.Witness (exactTask z) (payload a) :=
    (Thread.answer t).2.mpr ((answer _ _).mpr h)
  have k := (seen h t).mpr ((identified _ _ _).mpr ⟨rfl,e⟩)
  exact ⟨t,r,k,by rw [transparent];exact k,(copy_ok _).mpr (zero_wire _ _),
    (Thread.missing (b _) _).mpr t,(unique _ _).mpr e,fun _ v => trivial v,
    no_extension _ e,matched _ _,(same_answer _ _ _).mpr r,(same_projection_word _ _ _).1⟩

def accurate (g f : W → W) (z : W) :=
  let x := exactTask z
  let d := Center.atCenter (choose f) z
  Plain.sound x (g x) (choose f z) ∧ Plain.price x (g x) (choose f z)=1 ∧
  Register.exactSecond x (g x) (choose f z) ∧
  (∀ a, Reverse.missing d x a ↔ a=f z) ∧
  (∀ (H : Type) [Group H] (X F : H), Reverse.backward X F d x=1)

theorem clean_second {g f : W → W} (b : ∀ x, Built x (g x))
    {z : W} (m : best (exactTask z) (f z)) : accurate g f z := by
  obtain ⟨p,q,t⟩ := optimal b m
  let x := exactTask z
  let d := Center.atCenter (choose f) z
  have v : Plain.sound x (g x) (d x) := p
  refine ⟨p,q,t,fun a => ?_,(LiftAnswers.charge (b x) v q).2.2.2.2.2⟩
  exact (Reverse.obligatory (b x) v).trans
    ⟨fun h => (Thread.max_unique _).unique h m,fun e => e.symm ▸ m⟩

theorem unconditional :
    Free.board∈FP ∧ Function.Injective Free.board ∧ Free.name∈FP ∧
    Public (choose Free.name) ∧
    ∃ g∈FP, ∃ f, (∀ x, Built x (g x)) ∧ RunsOn Free.exams f ∧ receipts f∈FP ∧
      ∀ w, let z := Free.board w
        Test g z (Free.name z) ∧ accurate g Free.name z ∧
        observedAt f (exactTask z) (Free.name z) ∧ observedAt f (text z) (Free.other z) ∧
        charges f (exactTask z)=charges f (text z) ∧
        charges f (exactTask z)=(fullPrice (exactTask z),0) := by
  obtain ⟨g,p,b⟩ := Thread.build
  obtain ⟨f,q,r,a⟩ := Free.uniform
  exact ⟨Free.board_fp,Free.distinct,Free.names.1,public_choice Free.names.1,g,p,f,b,q,r,
    fun w => ⟨inspect b (Free.yes w) (Free.peak w),clean_second b (Free.peak w),a w⟩⟩

theorem collapse (e : P=NP) :
    ∃ g∈FP, ∃ m∈FP, ∃ f, (∀ x, Built x (g x)) ∧ RunsOn (fun _ => True) f ∧
      receipts f∈FP ∧ Public (choose m) ∧ ∀ z,
      best (exactTask z) (m z) ∧ accurate g m z ∧
      observedAt f (exactTask z) (m z) ∧
      charges f (exactTask z)=charges f (text z) ∧
      (on z → Test g z (m z)) := by
  obtain ⟨g,t,b⟩ := Thread.build
  obtain ⟨m,p,h⟩ := precise_iff.mpr e
  obtain ⟨f,q⟩ := Positive.Lap.uniform.mpr e
  exact ⟨g,t,m,p,f,b,q,receipts_fp q.1,public_choice p,fun z =>
    ⟨h _,clean_second b (h _),report q True.intro (h _),(perfect q true z).1,
      fun y => inspect b y (h z)⟩⟩

/-- The counterfactual exact selector and the explicit exponential
enumerator agree on the SAME maximum. Nothing here asserts the former
exists on the full domain without a hypothesis. -/
theorem exhaustive (z : W) {g : W → W} (b : ∀ x, Built x (g x)) :
    let x := exactTask z
    (Thread.ports x).card=2^(2*x.length+6) ∧
    (∀ a, Register.ideal x a=true ↔ Thread.candidate x a ∧
      ∀ w∈Thread.ports x, Thread.candidate x w → w≤a) ∧
    (∀ f : W → W, best x (f z) → Register.ideal x=choose f z) ∧
    (on z → ∃ a, Test g z a) := by
  let x := exactTask z
  obtain ⟨a,t,_⟩ := Thread.max_unique x
  refine ⟨(Register.exhaustive (b x)).2.2.2.2,Register.test_best x,?_,
    fun u => ⟨_,inspect b u t⟩⟩
  intro f h
  funext i
  exact decide_eq_decide.mpr ⟨fun p => (Thread.max_unique _).unique p h,fun e => e.symm ▸ h⟩

end
end KnotRoundTrip.Next.Spot

import Observation

/-! # A global table from any fixed witness finder

For a successful solver, place one jump at its particular witness. Ordinary
page addresses contain that slot's word, not its exponential numerical rank.
The comparisons use the original P closure API. No whole tape is constructed
by this reader, and no uniform evaluation of a varying level is assumed.
-/
namespace Selector
open Book Observation Shutters Shutters.Node Calibration PNP Complexity LivePairs FixedTests
open PNP.PrefixLanguage (Word)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def judge (t : Tag) (p earlier later : Bool) :=
  let node := t.1.1
  let g := t.1.2.1
  let a := t.1.2.2.1
  let u := t.1.2.2.2
  let D := if t.2.1 then false else
    if t.2.2 then p else if g then (p && !earlier) else (p && later)
  if node then if g then Template.value p D a u else !Template.value p D a u else p && u

def dye (q : Query) (choice : Word) : Ink := fun x => judge
    (fields x,decide (offset x < cap q),decide (offset x = width q)) (decide (yes q))
    (decide (prior.lt (word q (offset x)) choice)) (decide (prior.lt choice (word q (offset x))))

theorem if_dead {q : Query} (dead : ¬ yes q) (choice : Word) :
    Lawful q (dye q choice) := by
  have e : dye q choice = Template.paint false (fun _ => false) := by
    funext x
    cases x <;> simp [dye,judge,fields,Template.paint,dead]
  rw [e]
  exact Template.quiet (fun h => dead ((semantics q).mp h))

private theorem at_port (q : Query) {j : ℕ} (lt : j < (tape q).size) (i : ℕ) (le : i ≤ width q) :
    (if decide (i < cap q) then false else if decide (i = width q) then true
      else decide (prior.lt ((tape q).word j) (word q i))) = Template.once (cap q+j) i := by
  unfold Template.once
  have h := lt
  by_cases guard : i < cap q
  · simp [guard,show ¬ cap q + j < i by omega]
  by_cases last : i = width q
  · simp [last,width,h]
  have len := lift (le_of_not_gt guard) (lt_of_le_of_ne le last)
  simp only [decide_eq_true_eq,ite_eq_right guard,ite_eq_right last,word]
  rw [ite_eq_left (lt_of_le_of_ne le last)]
  exact decide_eq_decide.mpr (((tape q).index_lt len lt).trans (by omega))

private theorem at_gap (q : Query) {j : ℕ} (lt : j < (tape q).size) (i : ℕ) (le : i < width q) :
    (if decide (i < cap q) then false else if decide (i = width q) then true
      else !decide (prior.lt (word q i) ((tape q).word j))) = Template.once (cap q+j) (i+1) := by
  unfold Template.once
  by_cases guard : i < cap q
  · simp [guard,show ¬ cap q + j < i+1 by omega]
  have len := lift (le_of_not_gt guard) le
  simp only [decide_eq_true_eq,ite_eq_right guard,ite_eq_right le.ne,word,ite_eq_left le]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,(tape q).index_lt lt len]
  omega

theorem if_found {q : Query} {choice : Word} (good : Follow.Ext q choice) :
    Lawful q (dye q choice) := by
  obtain ⟨j,lt,e,hit⟩ := complete good
  subst choice
  have liveQ : yes q := ⟨_,good⟩
  have law := Template.one_switch (N:=width q) (j:=cap q+j) (hit:=Book.hit q)
    (by unfold width;omega) hit
  have eq (x : Node) (hx : Good (width q) x) :
      dye q ((tape q).word j) x = Template.paint true (Template.once (cap q+j)) x := by
    cases x with
    | start u => simp [dye,judge,fields,Template.paint,liveQ]
    | stop u => simp [dye,judge,fields,Template.paint,liveQ]
    | port i a u =>
      simp only [dye,judge,fields,offset,decide_eq_true liveQ,ite_true,Bool.false_eq_true,
        ite_false,Bool.true_and,Template.paint]
      exact congrArg (fun t => !Template.value true t a u) (at_port q lt i hx)
    | gap i a u =>
      simp only [dye,judge,fields,offset,decide_eq_true liveQ,ite_true,Bool.true_and,Template.paint]
      exact congrArg (fun t => Template.value true t a u) (at_gap q lt i hx)
  intro x hx b
  rw [eq _ (preserves _ b hx),eq _ hx]
  exact law x hx b

def Finder (f : Word → Word) := ∀ q : Query, yes q → Follow.Ext q (f (packed q))

theorem solver (h : PrefixLanguage.language ∈ P) : ∃ f ∈ FP, Finder f := by
  obtain ⟨f,hf,ok⟩ := Reading.of_decision h
  exact ⟨f,hf,fun q live => (Reading.special _ _).mp (ok q live)⟩

theorem correct {f : Word → Word} (solves : Finder f) (q : Query) :
    Lawful q (dye q (f (packed q))) := by
  by_cases y : yes q
  · exact if_found (solves _ y)
  · exact if_dead y _

private theorem comparison {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    ∃ k : ℕ, ∀ m ≥ k, ∀ z t, signature m z = signature m t →
      decide (prior.lt (f z) (g z)) = decide (prior.lt (f t) (g t)) := by
  let B : Language := {w | SingleFlip.Before (f w) (g w)}
  have h : B ∈ P := FPPred.mem_P (SingleFlip.before_FP hf hg)
  obtain ⟨k,capB⟩ := (test_iff B).mp h
  refine ⟨k,fun m le z t eq => ?_⟩
  exact decide_eq_decide.mpr (decide_eq_decide.mp ((capB.mono le).constant_on_types eq))

/-- Three fixed Boolean tests and a tag suffice to evaluate the constructed
color for every input and every page. -/
theorem realized (h : PrefixLanguage.language ∈ P) :
    ∃ k, QuotientWalk.Bicolor machine (base k) := by
  obtain ⟨f,hf,valid⟩ := solver h
  have fc := mem_FP_comp pairFst_mem_FP hf
  obtain ⟨i,readLive⟩ := (test_iff _).mp h
  obtain ⟨j,ab⟩ := comparison pairSnd_mem_FP fc
  obtain ⟨l,ba⟩ := comparison fc pairSnd_mem_FP
  let k := max i (max j l)
  let paint (p : Page) := dye p.q (f (packed p.q)) p.node
  have lit (p : Page) : paint p = judge (tag p) (decide (yes p.q))
      (decide (prior.lt (pairSnd (payload p)) (f (pairFst (payload p)))))
      (decide (prior.lt (f (pairFst (payload p))) (pairSnd (payload p)))) := by
    simp only [payload,pairFst_pair,pairSnd_pair];rfl
  have visible : DescentLaw.Descends Set.univ (base k) paint := by
    intro p _ r _ eq
    have tags : tag p = tag r := congrArg Prod.fst eq
    have viewEq : view k p.q = view k r.q := congrArg (fun z => z.2.1) eq
    have addr : signature k (payload p) = signature k (payload r) := congrArg (fun z => z.2.2.1) eq
    have yesEq : decide (yes p.q) = decide (yes r.q) := by
      have e := (readLive.mono (le_max_left i (max j l))).constant_on_types
        (u:=packed p.q) (v:=packed r.q) viewEq
      unfold PrefixLanguage.language packed at e
      exact decide_eq_decide.mpr (by simpa only [mem_pairLang_pair,yes] using decide_eq_decide.mp e)
    have x := ab k (by unfold k;omega) _ _ addr
    have y := ba k (by unfold k;omega) _ _ addr
    simp only [Function.comp_apply] at x y
    rw [lit,lit,tags,yesEq,x,y]
  obtain ⟨d,ok⟩ := (DescentLaw.factor_iff _ _ _).mp visible
  refine ⟨k,d,fun p a => ?_⟩
  rw [← ok p (Set.mem_univ _),← ok (machine.J a p) (Set.mem_univ _)]
  have law := correct valid p.q p.node p.valid a
  exact fun eq => (by decide : ∀ z : Bool, (!z) ≠ z) _ (law.symm.trans eq)
end
end Selector

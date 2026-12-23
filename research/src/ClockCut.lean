import ClockInclusion

/-! Clock labels are equal-length binary words in lexicographic order.
The two samples a0 and a1 are consecutive. A single physical
threshold at a0 tests "at or after", at a1 it tests "strictly later".
The whole answer profile of either sample has the SAME representative
h, chosen before a. There is no algorithmic hypothesis in this exchange. -/
namespace BarrierRoundTrip.Boundary
open Complexity
open Thread (candidate best Built)
open Stars (W)
open Shores (SAT3 repeated span)
open scoped Classical
noncomputable section

def tick (a : W) (i : Bool) := a++[i]
def attained (x a : W) (i : Bool) :=
  candidate x a ∧ ∃ b, candidate x b ∧ tick a i ≤ tick b false

theorem lift_lt {a b : W} (len : a.length=b.length) (lt : a<b) (r s : Bool) :
    tick a r < tick b s := by
  change List.Lex (· < ·) a b at lt
  induction lt with
  | nil => simp at len
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons (ih (by simpa using len))

theorem successive (a : W) : tick a false < tick a true := by
  induction a with
  | nil => exact List.Lex.rel (by decide)
  | cons _ _ ih => exact List.Lex.cons ih

theorem adjacent (a c : W) (size : c.length=a.length+1) :
    ¬(tick a false < c ∧ c < tick a true) := by
  induction c using List.reverseRecOn with
  | nil => simp at size
  | append_singleton b t _ =>
    have len : a.length=b.length := by simp at size;exact size.symm
    change ¬(tick a false < tick b t ∧ tick b t < tick a true)
    rintro ⟨l,r⟩
    rcases lt_trichotomy a b with lt|eq|gt
    · exact not_lt_of_ge (lift_lt len lt true t).le r
    · subst b;cases t <;> simp_all
    · exact not_lt_of_ge (lift_lt len.symm gt t false).le l

theorem rules {a b : W} (len : a.length=b.length) :
    (tick a false ≤ tick b false ↔ a≤b) ∧ (tick a true ≤ tick b false ↔ a<b) := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact ⟨iff_of_true (lift_lt len lt _ _).le lt.le,iff_of_true (lift_lt len lt _ _).le lt⟩
  · subst b
    exact ⟨iff_of_true le_rfl le_rfl,iff_of_false (not_le_of_gt (successive a)) (lt_irrefl _)⟩
  · exact ⟨iff_of_false (not_le_of_gt (lift_lt len.symm gt _ _)) (not_le_of_gt gt),
      iff_of_false (not_le_of_gt (lift_lt len.symm gt _ _)) (not_lt_of_ge gt.le)⟩

theorem clocks (x a : W) :
    (attained x a false ↔ initial x a) ∧ (attained x a true ↔ further x a) := by
  constructor
  · constructor
    · rintro ⟨ca,b,cb,e⟩
      exact ⟨b,ca,cb,(rules (ca.1.trans cb.1.symm)).1.mp e⟩
    · rintro ⟨b,ca,cb,e⟩
      exact ⟨ca,b,cb,(rules (ca.1.trans cb.1.symm)).1.mpr e⟩
  · constructor
    · rintro ⟨ca,b,cb,e⟩
      exact ⟨b,ca,cb,(rules (ca.1.trans cb.1.symm)).2.mp e⟩
    · rintro ⟨b,ca,cb,e⟩
      exact ⟨ca,b,cb,(rules (ca.1.trans cb.1.symm)).2.mpr e⟩

def represents (x h : W) :=
  ∀ a, (initial x a ↔ admits x a h) ∧ (further x a ↔ advance x a h)

theorem one_word (x h : W) : represents x h ↔ best x h := by
  constructor
  · intro f
    obtain ⟨a,u,_⟩ := Thread.max_unique x
    have ok := (f a).1.mp ((inclusion _ _).2.1.mpr u.1)
    exact ⟨ok.2.1,fun b cb => (u.2 b cb).trans ok.2.2⟩
  · intro top a
    refine ⟨⟨fun p => ?_,fun h => ⟨_,h⟩⟩,⟨?_,fun h => ⟨_,h⟩⟩⟩
    · have ca := (inclusion _ _).2.1.mp p
      exact ⟨ca,top.1,top.2 a ca⟩
    · rintro ⟨b,ca,cb,lt⟩
      exact ⟨ca,top.1,lt.trans_le (top.2 b cb)⟩

theorem exchange (x : W) : ∃! h, represents x h := by
  simp_rw [one_word]
  exact Thread.max_unique x

theorem fixed_before (x : W) :
    ∃! h, candidate x h ∧ ∀ a i, (attained x a i ↔ candidate x a ∧ tick a i ≤ tick h false) := by
  have condition (h : W) : (candidate x h ∧
        ∀ a i, (attained x a i ↔ candidate x a ∧ tick a i ≤ tick h false)) ↔ best x h := by
    constructor
    · rintro ⟨ch,f⟩
      refine ⟨ch,fun a ca => ?_⟩
      have on := (clocks x a).1.mpr ((inclusion x a).2.1.mpr ca)
      exact (rules (ca.1.trans ch.1.symm)).1.mp (((f a false).mp on).2)
    · intro top
      refine ⟨top.1,fun a i => ?_⟩
      constructor
      · rintro ⟨ca,b,cb,e⟩
        exact ⟨ca,e.trans ((rules (cb.1.trans top.1.1.symm)).1.mpr (top.2 _ cb))⟩
      · rintro ⟨ca,e⟩;exact ⟨ca,_,top.1,e⟩
  simp_rw [condition]
  exact Thread.max_unique x

def Selector := ∃ f ∈ FP, ∀ x, represents x (f x)

theorem selector_iff : Selector ↔ P = NP := by
  constructor
  · rintro ⟨f,hf,ok⟩
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    exact (Shores.side_fp hf).of_iff fun x =>
      (Thread.answer ((one_word x _).mp (ok x))).1
  · intro he
    obtain ⟨g,fg,b⟩ := Thread.build
    obtain ⟨f,ff,give⟩ := Stars.find_of_eq he
    refine ⟨f ∘ g,mem_FP_comp fg ff,fun x => (one_word x _).mpr ?_⟩
    exact (Thread.missing (b x) _).mp (give _ (Thread.original_domain (b x)).1.2.1)

theorem location {x y : W} (ok : Built x y) (a : W) :
    ((attained x a false ∧ ¬attained x a true) ↔ Plain.spare y a) ∧
    (∀ i, (decide (attained x a false) ^^ decide (attained x a true)) =
      (Preset.alarmBit y a Preset.experiment i ^^ Preset.elapsedBit y a Preset.experiment i)) := by
  simp_rw [(clocks x a).1,(clocks x a).2]
  refine ⟨(remaining ok a).2.1,fun i => ?_⟩
  rw [(concrete ok a).1,Preset.phase_law ok,show Preset.experiment.shift=true by decide,Bool.and_true]

/-- A deterministic fast decider, if one exists, still has to return
two different answers at the neighbouring instants. -/
theorem separate_even_if_easy (x : W) {H : W → Bool}
    (correct : ∀ a, H a=true ↔ further x a) :
    ∃! a, candidate x a ∧ H a=false := by
  have e (a : W) : candidate x a ∧ H a=false ↔ single x a := by
    rw [single,(inclusion _ _).2.1,← correct]
    cases H a <;> simp
  simp_rw [e];exact unique x
end
end BarrierRoundTrip.Boundary
#print axioms BarrierRoundTrip.Boundary.adjacent
#print axioms BarrierRoundTrip.Boundary.exchange
#print axioms BarrierRoundTrip.Boundary.fixed_before
#print axioms BarrierRoundTrip.Boundary.selector_iff
#print axioms BarrierRoundTrip.Boundary.location
#print axioms BarrierRoundTrip.Boundary.separate_even_if_easy

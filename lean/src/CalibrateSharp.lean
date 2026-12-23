import CalibrateMerge

/-! Intersection of all sound responses at an unrevealed phase.
The raw accounting differs from the accounting after retaining only
actual candidates. The latter gives exactly (1,3) on an active source.
In contrast, an answer rule which knows the phase can have (1,1). -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

open Finset
open Reverse (norm firstSet)
def both : Gate := fun z a => decide (a=tag z ∨ best (cold z) a)
def together (D : Gate) (z : W) := Center.atCenter D z
def kept (D : Gate) (z : W) (x : W) := norm (together D z) x

theorem necessary (b : ∀ u, Built u (g u)) (p : initial g D) (q : safe g D) (w a : W) :
    both (panel w) a=true → D (panel w) a=true := by
  intro h
  rcases of_decide_eq_true h with rfl|t
  · exact before b p w
  exact Plain.says_no (b _) ((Thread.missing (b _) _).mpr t) _ (q w)
theorem valid (b : ∀ u, Built u (g u)) : initial g both ∧ safe g both := by
  constructor
  · intro w
    apply (Latch.includes_max (b _) (upper w) (together both (panel w))).mpr
    change both _ _=true
    exact decide_eq_true (.inl rfl)
  intro w
  obtain ⟨a,h,_⟩ := Thread.max_unique (cold (panel w))
  apply (Latch.includes_max (b _) h (together both (panel w))).mpr
  change both _ _=true
  exact decide_eq_true (.inr h)

theorem apart (h : w∈SAT.language) (p : best (cold (panel w)) a) :
    a≠tag (panel w) ∧ ¬candidate (warm (panel w)) a := by
  have e := ((Spot.guard_first (panel w)).trans (Spot.panel_on w)).mpr h
  obtain ⟨v,t,q⟩ := e
  have l := Guard.higher t q
  change Guard.start (cold (panel w)) < _ at l
  rw [←(unchanged _).2] at l
  have r := l.trans_le (p.2 _ (Shape.accepted t))
  exact ⟨r.ne',fun j => r.not_ge ((upper _).2 a j)⟩

theorem leftSet (w : W) :
    let z := panel w
    firstSet (together both z) (warm z)={tag z} := by
  ext a
  rw [Reverse.first_mem,Reverse.selected,together,Center.atCenter,both,decide_eq_true_iff,
    mem_singleton]
  constructor
  · rintro ⟨e|u,t⟩
    · exact e
    by_cases s : w∈SAT.language
    · exact ((apart s u).2 t).elim
    exact (Thread.max_unique _).unique u ((first_truth _).mpr s)
  rintro rfl
  exact ⟨.inl rfl,(upper _).1⟩

theorem rightSet (p : best (cold (panel w)) a) :
    let z := panel w
    firstSet (together both z) (cold z)={tag z,a} := by
  ext v
  rw [Reverse.first_mem,Reverse.selected,together,Center.atCenter,both,decide_eq_true_iff,
    mem_insert,mem_singleton]
  constructor
  · rintro ⟨e|u,_⟩
    · exact .inl e
    exact .inr ((Thread.max_unique _).unique u p)
  rintro (rfl|rfl)
  · exact ⟨.inl rfl,(present _).2.2.2.1⟩
  exact ⟨.inr p,p.1⟩

theorem pay (b : ∀ u, Built u (g u)) (w : W) :
    let z := panel w
    price (warm z) (g (warm z)) (kept both z (warm z))=1 ∧
    price (cold z) (g (cold z)) (kept both z (cold z))=(if w∈SAT.language then 3 else 1) ∧
    (w∈SAT.language →
      discarded (cold z) (g (cold z)) (kept both z (cold z))={tag z} ∧
      Top.signed (cold z) (g (cold z)) (kept both z (cold z))=0 ∧
      B2.links (Top.loop (cold z) (g (cold z)) (kept both z (cold z))) 1 ∧
      B2.coloured (price (cold z) (g (cold z)) (kept both z (cold z)):ℤ)) := by
  let z := panel w
  let A := together both z
  have start : sound (warm z) (g (warm z)) (A (warm z)) := (valid b).1 w
  have stop : sound (cold z) (g (cold z)) (A (cold z)) := (valid b).2 w
  have f : price (warm z) (g (warm z)) (norm A (warm z))=1 := by
    obtain ⟨u,v,_⟩ := Reverse.original (D:=A) (b _) start
    have t : (firstSet A (warm z)).card=1 :=
      (congrArg card (leftSet w)).trans (card_singleton _)
    omega
  obtain ⟨a,p,_⟩ := Thread.max_unique (cold z)
  have m : discarded (cold z) (g (cold z)) (norm A (cold z))=({tag z,a} : Finset W).erase a := by
    rw [←Reverse.agreement (b _)]
    ext v
    have j : best (cold z) v ↔ v=a := ⟨fun q => (Thread.max_unique _).unique q p,fun e => e.symm ▸ p⟩
    have u : firstSet A (cold z)={tag z,a} := rightSet p
    rw [Reverse.last_mem,Reverse.active,←Reverse.first_mem,u,j,mem_erase,and_comm]
  refine ⟨f,?_,fun t => ?_⟩
  · change price (cold z) _ (norm A (cold z))=_
    rw [Plain.amount (b _),m]
    by_cases t : w∈SAT.language
    · have n := (apart t p).1.symm
      rw [ite_eq_left t,erase_insert_of_ne n,erase_singleton]
      simp
    have e := (Thread.max_unique _).unique p ((first_truth w).mpr t)
    rw [ite_eq_right t,e,Finset.pair_eq_singleton,erase_singleton,card_empty]
  have n := (apart t p).1.symm
  rw [erase_insert_of_ne n,erase_singleton] at m
  change discarded (cold z) (g (cold z)) (norm A (cold z))={tag z} at m
  obtain ⟨s,k,_⟩ := Top.pair (b _) (Reverse.preserves (D:=A) (b _) stop)
  rw [m,card_singleton] at k
  exact ⟨m,s,k,by
    change B2.coloured (price (cold z) _ (norm A (cold z)):ℤ)
    rw [Plain.amount (b _),m,card_singleton,B2.fox_test];decide⟩

theorem calibrated (b : ∀ u, Built u (g u)) (eq : P=NP) :
    ∃ E, Public E ∧ safe g E ∧ ∀ w,
      let z := panel w
      price (warm z) (g (warm z)) (old z)=1 ∧ price (cold z) (g (cold z)) (E z)=1 ∧
      exactSecond (cold z) (g (cold z)) (E z) ∧
      (changed old E z ↔ Spot.exceptional true z 0) ∧ ¬loss g E z := by
  obtain ⟨f,p,q⟩ := Spot.precise_iff.mpr eq
  let E := Spot.choose f
  have v : safe g E := fun w => (Spot.optimal b (q (panel w))).1
  have i : initial g old := fun w => (always b w).1
  refine ⟨_,Spot.public_choice p,v,fun w => ?_⟩
  obtain ⟨_,u,r⟩ := Spot.optimal b (q (panel w))
  have t := paid b i v w
  have n : ¬loss g E (panel w) :=
    fun h => (t.2.2.2 h).2 r
  exact ⟨(always b w).2.1,u,r,(or_iff_left n).symm.trans t.2.1,n⟩
end
end KnotRoundTrip.Next.Calibration

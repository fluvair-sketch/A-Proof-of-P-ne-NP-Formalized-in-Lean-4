import ACut

/-! A small residual produces a verifier with few accepting paths.
Certificates here are distinct strings, not particular computations
used to check those strings and not complete tableau extensions. -/
namespace KnotRoundTrip.Next.Ambiguity
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built allowed candidate best leading)
open Plain (sound)
open Register (Gate origin)
open Stars (W)
open Guard (start word)
open TwistWord (positive surplus)
open scoped Classical
noncomputable section

variable {g : W → W} {d : Gate} {x y a h : W}

theorem quick_miss (p : Public d) : FPPred (misses d) := by
  have args := mem_FP_pair Guard.word_fp (mem_FP_comp Guard.word_fp Guard.start_fp)
  exact (p.comp args).of_iff (fun z => by simp [misses])

theorem table {X A : W → W} (f : X∈FP) (k : A∈FP) (p : Public d) :
    FPPred (fun z => A z∈positive (X z) d) := by
  have reject := (Sign.public_cut p).comp (mem_FP_pair f k)
  have root := Board.eq_fp k (mem_FP_comp f (Shores.repeated_fp false))
  apply (root.not.and reject).of_iff
  intro z
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,Sign.lift,Sign.cut,
    Bool.and_eq_true_iff,decide_eq_true_iff,positive,Finset.mem_filter]
  exact ⟨fun ⟨a,r,t⟩ => ⟨allowed.mpr t.1.1,a,t,r⟩,fun ⟨_,a,t,r⟩ => ⟨a,r,t⟩⟩

theorem quick_upper (p : Public d) :
    FPPred (fun z => pairSnd z∈upper d (word (pairFst z))) := by
  have u := mem_FP_comp pairFst_mem_FP Guard.word_fp
  apply ((table u pairSnd_mem_FP p).and
    (Thread.leading_fp (mem_FP_comp u Guard.start_fp) pairSnd_mem_FP)).of_iff
  intro z
  rw [upper,Finset.mem_filter]
  apply and_congr_right
  intro q
  exact Thread.leading_iff _ _ ((Guard.preset (pairFst z)).1.1.trans
    (allowed.mp (Finset.mem_filter.mp q).1).symm)

theorem higher_iff (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    (upper d (word z)).Nonempty ↔ z∈SAT.language := by
  constructor
  · rintro ⟨a,t⟩
    by_contra no
    have k := upper_mem.mp t
    exact not_lt_of_ge (((Guard.top z).mpr no).2 _ k.1.2.1.1) k.2
  intro yes
  let x := word z
  obtain ⟨h,t,_⟩ := Thread.max_unique x
  have st : candidate x (start x) := (Guard.preset z).1
  have ne : start x≠h := fun e => (Guard.top z).mp (e.symm ▸ t : best x (start x)) yes
  have l := lt_of_le_of_ne (t.2 _ st) ne
  have o : h≠origin x := by
    intro r
    have side := (Thread.answer t).1.mpr
      ((ThreeSAT.mem_language_iff_witness x).mpr ⟨[],Guard.empty z⟩)
    rw [r,origin,Shores.repeated_side] at side;contradiction
  exact ⟨h,Finset.mem_filter.mpr ⟨culprit (b x) (s x) t o,l⟩⟩

theorem direct (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W)
    (e : ¬misses d z) : z∈SAT.language := by
  by_contra no
  have u := (Guard.top z).mpr no
  exact e (Plain.says_no (b _) ((Thread.missing (b _) _).mpr u) _ (s _))

/-- If the known candidate is allowed, use one trivial certificate.
If it is refused, accept precisely the upper candidates. -/
def records (d : Gate) (z : W) :=
  if misses d z then upper d (word z) else ({[]} : Finset W)

theorem quick_records (p : Public d) :
    FPPred (fun z => pairSnd z∈records d (pairFst z)) := by
  have u := (quick_miss p).comp pairFst_mem_FP
  apply ((u.and (quick_upper p)).or (u.not.and (Board.eq_fp pairSnd_mem_FP
    (constFn_mem_FP [])))).of_iff
  intro z;by_cases h : misses d (pairFst z) <;> simp [records,h]

theorem decision (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    (records d z).Nonempty ↔ z∈SAT.language := by
  by_cases t : misses d z
  · rw [records,ite_eq_left t];exact higher_iff b s z
  rw [records,ite_eq_right t]
  exact iff_of_true (Finset.singleton_nonempty _) (direct b s z t)

theorem cardinal (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    (records d z).card = (if misses d z then excess d z else 1) ∧
    (records d z).card ≤ max 1 (surplus (word z) (g (word z)) d).card := by
  obtain ⟨_,le,_,eq⟩ := exact b s z
  by_cases t : misses d z
  · rw [ite_eq_left t,Nat.add_zero] at eq
    rw [records,ite_eq_left t,eq,ite_eq_left t]
    exact ⟨rfl,le.trans (le_max_right ..)⟩
  rw [records,ite_eq_right t,Finset.card_singleton,ite_eq_right t]
  exact ⟨rfl,le_max_left ..⟩

theorem sizes (d : Gate) (z : W) (a : W) (v : a∈records d z) :
    a.length ≤ Shores.span (word z) := by
  rw [records] at v
  split at v
  · exact (upper_mem.mp v).1.2.1.1.1.le
  rw [Finset.mem_singleton] at v;subst a;exact Nat.zero_le _

theorem no_false (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    0 < excess d z → z∈SAT.language := by
  have e := (exact b s z).2.2.2
  intro t
  exact (higher_iff b s z).mp (Finset.card_pos.mp (by omega))

theorem signal (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    z∈SAT.language ↔ ¬misses d z ∨ 0<excess d z := by
  constructor
  · intro h
    by_cases t : misses d z
    · have a := Finset.card_pos.mpr ((decision b s z).mpr h)
      rw [(cardinal b s z).1,ite_eq_left t] at a;exact Or.inr a
    exact Or.inl t
  exact fun t => t.elim (direct b s z) (no_false b s z)

end
end KnotRoundTrip.Next.Ambiguity

import OwnDonorTripleData

/-! If the outgoing WORK pair has no real donor, either a selected
old WORK pair is already unsupported by real donors, or three different
real donors each miss exactly one of the three specified WORK cells. -/
namespace CoastlineQ.Own.Witnesses
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Lineage
open Donors (Slot)
open scoped Classical
noncomputable section

private def omitOne (i : Fin 3) : Fin 2 → Fin 3 :=
  if i=0 then Tickets.two 1 2 else if i=1 then Tickets.two 0 2 else Tickets.two 0 1

private theorem omit_injective : ∀ (i : Fin 3) (p q : Fin 2),
    omitOne i p = omitOne i q → p=q := by decide

private theorem covers : ∀ i k : Fin 3, k≠i → ∃ u, omitOne i u=k := by decide

private theorem ordered (i : Fin 3) : StrictMono (fun u => rowIndex (tri (omitOne i u))) := by
  intro p q lt
  fin_cases p <;> fin_cases q <;>
    first | exact False.elim (by revert lt;decide) | fin_cases i <;> decide

variable {j : ℕ} {A : TM j} {x : Qualified A} {U : Qualified A → Prop}
    {S : Set Bits} {t h : ℕ} {a : Addr} {r : Row (packet A x)}

theorem no_three (norm : Reset.marked A) (fam : Family A x U)
    (k : Kept (packet A x) S t h a r)
    (fixed : ∀ y, present A U t r.ctrl y → cells A t y (.out r.ctrl.outHead)=r.old (.inr true))
    (missing : ¬havePair A U (t+1) (r.post a).ctrl a (r.post a).values) :
    ¬∃ y, present A U t r.ctrl y ∧ ∀ i : Fin 3,
      cells A t y (extendAddr r.ctrl a (tri i))=r.old (tri i) := by
  rintro ⟨y,presentY,yes⟩
  have actual : together A U t r.ctrl a r.old := by
    refine ⟨y,presentY,?_⟩
    intro i
    cases i with
    | inl u =>
      fin_cases u
      · exact yes 0
      · exact yes 1
    | inr b =>
      cases b
      · exact yes 2
      · exact fixed y presentY
  have step := actual_advance norm fam k.active.2.1
    ((distinctB_correct _).mp k.active.2.2.1) ((consistentB_correct _ _).mp k.active.2.2.2) actual
  have aligned := cast fam (show t+1≤(packet A x).d from k.active.1) step
  apply missing
  change havePair A U (t+1) (Stop.project (packet A x).w (Staged.after (packet A x) r.ctrl r.old))
    a (Staged.contents (packet A x) r.ctrl a r.old)
  rw [aligned]
  exact step

private theorem targets (work : WorkPair a) (k : Kept (packet A x) S t h a r)
    (none : ¬Child A x U S t h a r)
    (no : ¬∃ y, present A U t r.ctrl y ∧ ∀ i : Fin 3,
      cells A t y (extendAddr r.ctrl a (tri i))=r.old (tri i)) :
    ∀ i, a i ≠ Writable.work r.ctrl.workHead := by
  have old : havePair A U t r.ctrl a r.pre.values := by
    by_contra fail
    exact none ⟨Sum.inl,fun _ _ h => h,(distinctB_correct _).mp k.active.2.2.1,work,k.pair,fail⟩
  obtain ⟨y,p,hit⟩ := old
  intro i eq
  have same := ((consistentB_correct _ _).mp k.active.2.2.2) (.inl i) (.inr false) eq
  apply no
  refine ⟨y,p,?_⟩
  intro u
  fin_cases u
  · exact hit 0
  · exact hit 1
  · change cells A t y (.work r.ctrl.workHead)=r.old (.inr false)
    rw [←eq]
    exact (hit i).trans same

private theorem distinct (inj : Function.Injective a)
    (apart : ∀ i, a i ≠ Writable.work r.ctrl.workHead) :
    Function.Injective (fun i => extendAddr r.ctrl a (tri i)) := by
  have diff : a 0 ≠ a 1 := fun e => (by decide : (0 : Fin 2)≠1) (inj e)
  intro i u eq
  fin_cases i <;> fin_cases u <;>
    first
    | rfl
    | exact (diff eq).elim
    | exact (diff eq.symm).elim
    | exact (apart 0 eq).elim
    | exact (apart 0 eq.symm).elim
    | exact (apart 1 eq).elim
    | exact (apart 1 eq.symm).elim

theorem branch (norm : Reset.marked A) (fam : Family A x U)
    (work : WorkPair a) (k : Kept (packet A x) S t h a r)
    (fixed : ∀ y, present A U t r.ctrl y → cells A t y (.out r.ctrl.outHead)=r.old (.inr true))
    (missing : ¬havePair A U (t+1) (r.post a).ctrl a (r.post a).values) :
    Child A x U S t h a r ∨ Triple A x U t a r := by
  by_cases child : Child A x U S t h a r
  · exact .inl child
  have no := no_three norm fam k fixed missing
  have apart := targets work k child no
  have inj := distinct (r:=r) ((distinctB_correct _).mp k.active.2.2.1) apart
  have allWork (u : Fin 3) : ∃ p, extendAddr r.ctrl a (tri u) = .work p := by
    fin_cases u
    · exact work 0
    · exact work 1
    · exact ⟨r.ctrl.workHead,rfl⟩
  have each (i : Fin 3) : ∃ y, present A U t r.ctrl y ∧
      ∀ u : Fin 3, cells A t y (extendAddr r.ctrl a (tri u))=r.old (tri u) ↔ u≠i := by
    let f := fun j => tri (omitOne i j)
    have separate : Function.Injective (fun j => extendAddr r.ctrl a (f j)) :=
      fun p q e => omit_injective i p q (inj e)
    have actual : havePair A U t r.ctrl (fun j => extendAddr r.ctrl a (f j))
        (fun j => r.old (f j)) := by
      by_contra bad
      have support := NativeJoin.prior_at k.support f (ordered i) separate
      exact child ⟨f,ordered i,separate,fun j => allWork (omitOne i j),
        (Backward.see _ _ _ _ _ _).mp support,bad⟩
    obtain ⟨y,p,hit⟩ := actual
    have rest (u : Fin 3) (e : u≠i) : cells A t y (extendAddr r.ctrl a (tri u))=r.old (tri u) := by
      obtain ⟨j,rfl⟩ := covers i u e
      exact hit j
    refine ⟨y,p,fun u => ⟨?_,rest u⟩⟩
    intro yes eq
    subst u
    exact no ⟨y,p,fun u => by
      by_cases e : u=i
      · rw [e];exact yes
      exact rest _ e⟩
  choose donor evidence using each
  refine .inr ⟨work,inj,no,donor,?_,fun i =>
    ⟨(evidence i).1,fixed _ (evidence i).1,(evidence i).2⟩⟩
  intro i u same
  by_contra ne
  have yes := ((evidence u).2 i).mpr ne
  rw [←same] at yes
  exact ((evidence i).2 i).mp yes rfl

end
end CoastlineQ.Own.Witnesses
#print axioms CoastlineQ.Own.Witnesses.no_three
#print axioms CoastlineQ.Own.Witnesses.branch

import OwnPortOrder
import OwnPortContext

/-! Querying a context as an oracle and implementing its answer
by raw bit probes are different units of work. A balanced first
question costs at least half the active sites in the latter model. -/
namespace CoastlineQ.Own.Port.Board
open Complexity Complexity.CircuitCode
open PNP.Replay
open PNP.Weaving (Supply)
open Needle (Bits Probe)
open scoped Classical
noncomputable section

variable {E r h t : ℕ} {σ : Type} (b : Board E)

theorem question_cost (S : Finset (Slot E)) (f : Bits → Bool)
    (P : Probe σ Bool) (good : ∀ i∈S, P.answer (b.codes i).encode t=some (f (b.codes i).encode)) :
    ∃ a, (b.arm S f a).card ≤ (P.used b.base t ∩ S.image b.site).card ∧
      (b.arm S f a).card≤t := by
  obtain ⟨a,off⟩ : ∃ a, P.answer b.base t≠some a := by
    cases P.answer b.base t with
    | none => exact ⟨false,by decide⟩
    | some u => exact ⟨!u,by cases u <;> decide⟩
  have sub : (b.arm S f a).image b.site ⊆ P.used b.base t ∩ S.image b.site := by
    intro k m
    obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨yes,eq⟩ := Finset.mem_filter.mp l
    refine Finset.mem_inter.mpr ⟨?_,Finset.mem_image_of_mem _ yes⟩
    by_contra no
    have same : P.state (b.codes i).encode t=P.state b.base t :=
      P.agree fun k used => (b.single i).2.2.2 _ (fun e => no (e ▸ used))
    have e : P.answer (b.codes i).encode t=P.answer b.base t := congrArg P.out same
    exact off (e.symm.trans ((good i yes).trans (congrArg some eq)))
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ b.sites] at card
  exact ⟨a,card,card.trans ((Finset.card_le_card Finset.inter_subset_left).trans (P.size _ _))⟩

theorem first {Q : Bits → Bits → Bool} {p : Dialogue Bool r (h+1)}
    (ok : b.solves Q p) (exactSize : 2^E=2^(h+1)*(r+1)) :
    ∃ (v : Bits) (rest : Bool → Dialogue Bool r h),
      p=Dialogue.ask (fun c => Q b.commonCNF.encode (c++v)) rest ∧
      ∀ bit, (b.arm Finset.univ (fun c => Q b.commonCNF.encode (c++v)) bit).card=2^h*(r+1) := by
  have force := b.forced_order ok exactSize
  cases p with
  | stop _ => exact (Nat.succ_ne_zero h force).elim
  | read _ _ => exact (Nat.succ_ne_zero h force).elim
  | ask f rest =>
    obtain ⟨⟨v,eq⟩,_⟩ := ok.1
    have e : f=fun c => Q b.commonCNF.encode (c++v) := funext eq
    subst f
    exact ⟨v,rest,rfl,fun a => (force a).1⟩

def AnswerCost (v : Bits) (s : Supply) (k : ℕ) :=
  ∀ (σ : Type) (P : Probe σ Bool) (t : ℕ),
    (∀ i, P.answer (b.codes i).encode t=some (b.outcome s i v)) →
      k≤(P.used b.base t ∩ Finset.univ.image b.site).card ∧ k≤t

theorem price (s : Supply) {p : Dialogue Bool r (h+1)}
    (ok : b.solves s.reader.answers p) (exactSize : 2^E=2^(h+1)*(r+1)) :
    ∃ (v : Bits) (rest : Bool → Dialogue Bool r h),
      p=Dialogue.ask (fun c => s.reader.answers b.commonCNF.encode (c++v)) rest ∧
      b.AnswerCost v s (2^h*(r+1)) := by
  obtain ⟨v,rest,e,even⟩ := b.first ok exactSize
  refine ⟨v,rest,e,fun _ P t yes => ?_⟩
  obtain ⟨a,f⟩ := b.question_cost Finset.univ
    (fun c => s.reader.answers b.commonCNF.encode (c++v)) P (t:=t) (fun i _ => yes i)
  rwa [even a] at f

theorem sharp (s : Supply) (bound : 2^E=2^(h+1)*(r+1)) :
    (∃ p : Dialogue Bool r (h+1), b.solves s.reader.answers p) ∧
      ∀ p : Dialogue Bool r (h+1), b.solves s.reader.answers p →
        b.Balanced Finset.univ p ∧
        ∃ (v : Bits) (rest : Bool → Dialogue Bool r h),
          p=Dialogue.ask (fun c => s.reader.answers b.commonCNF.encode (c++v)) rest ∧
          b.AnswerCost v s (2^h*(r+1)) := by
  exact ⟨(b.reader s r _).mpr bound.le,fun _ h => ⟨b.forced_order h bound,b.price s h bound⟩⟩

end
end CoastlineQ.Own.Port.Board
#print axioms CoastlineQ.Own.Port.Board.question_cost
#print axioms CoastlineQ.Own.Port.Board.sharp

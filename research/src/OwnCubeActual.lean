import OwnCubeSource
import OwnStrictProbe

/-! A global row finder has to spend the extra read on at least
one of the original board codes, even if the unmarked center is
allowed to return arbitrarily late. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM Complexity.CircuitCode
open PNP.Replay
open Port
open KnotRoundTrip.Next
open Feedback.Native
open FinalWeave.Cube
open Needle (Probe)
open scoped Classical
noncomputable section

variable {E k t : ℕ} {σ : Type} (b : Board E) {R : W → W} {P : Probe σ W}

theorem away (base : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (i : Slot E) : b.row i≠defend R b.page b.base := by
  have why : ¬Coast.Good Shore.body Shore.width b.page b.base :=
    fun ok => no ((Shore.original _).mpr ⟨b.valid,b.base,base.short,ok⟩)
  have fail := (audit _ b.valid b.base).mp why
  intro eq
  have yes := base.pass i
  rw [eq] at yes
  exact fail.2 yes

def AtCenter (P : Probe σ W) (R : W → W) :=
  ∃ t, P.answer b.base t=some (defend R b.page b.base)

def OnBoard (P : Probe σ W) :=
  ∀ i, ∃ t, P.answer (b.codes i).encode t=some (b.row i)

theorem touched (base : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (center : AtCenter b P R) {i : Slot E} (ready : b.answer P t i=some (b.row i)) :
    b.site i∈P.used b.base t := by
  obtain ⟨k,hit⟩ := center
  by_contra absent
  have same : P.state (b.codes i).encode t=P.state b.base t :=
    P.agree fun a tested => (b.single i).2.2.2 a (fun e => absent (e ▸ tested))
  have answer : P.answer b.base t=some (b.row i) := (congrArg P.out same).symm.trans ready
  exact away b base no audit i (Option.some.inj
    ((P.frozen answer (le_max_left t k)).symm.trans (P.frozen hit (le_max_right t k))))

theorem strict_count (base : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (center : AtCenter b P R) (S : Finset (Slot E)) (t : ℕ) :
    (S.filter (fun i => b.answer P t i=some (b.row i))).card ≤
      (P.used b.base t ∩ S.image b.site).card ∧
    (S.filter (fun i => b.answer P t i=some (b.row i))).card ≤ t := by
  let T := S.filter (fun i => b.answer P t i=some (b.row i))
  have sub : T.image b.site⊆P.used b.base t ∩ S.image b.site := by
    intro a used
    obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp used
    obtain ⟨m,ans⟩ := Finset.mem_filter.mp l
    exact Finset.mem_inter.mpr ⟨touched b base no audit center ans,Finset.mem_image_of_mem _ m⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ b.sites] at count
  exact ⟨count,count.trans ((Finset.card_le_card Finset.inter_subset_left).trans (P.size _ _))⟩

theorem slow (base : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (center : AtCenter b P R) (valid : OnBoard b P)
    (S : Finset (Slot E)) (large : S.Nonempty) :
    ∃ i∈S, S.card≤P.depth (b.codes i).encode := by
  have big := Finset.card_pos.mpr large
  have bound := (strict_count b base no audit center S (S.card-1)).2
  by_contra! fast
  have all : S⊆S.filter (fun i => b.answer P (S.card-1) i=some (b.row i)) := by
    intro i m
    obtain ⟨t,h⟩ := valid i
    have l := fast i m
    exact Finset.mem_filter.mpr ⟨m,P.frozen (P.exact h).2.1 (by omega)⟩
  have b' := (Finset.card_le_card all).trans bound
  omega

theorem outside_time (base : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (center : AtCenter b P R) (valid : OnBoard b P) (S : Finset W) (small : S.card<2^E) :
    ∃ i∈live b S, 2^E≤S.card+P.depth (b.codes i).encode := by
  have all := count b S
  have pos := Finset.card_pos.mp (show 0<(live b S).card by omega)
  obtain ⟨i,h,t⟩ := slow b base no audit center valid _ pos
  exact ⟨i,h,by omega⟩

variable (M : TM k) {U : ℕ → ℕ}

theorem actual (base : Center b) (no : b.page∉Shore.Q)
    (audit : Crossing.contest R) (run : M.ComputesInTime R U)
    (S : Finset W) (small : S.card<2^E) :
    ∃ i∈live b S, ∃ t f,
      M.reachesIn t (M.initCfg (pair b.page (b.codes i).encode)) f ∧ M.halted f ∧
      f.output.HasOutput (b.row i) ∧ t≤U (2*b.page.length+2+b.base.length) ∧
      2*b.page.length+3+2^E≤S.card+t := by
  let P := Needle.skip M b.page
  have center : AtCenter b P R := ⟨_,Needle.computes_at M b.page run _⟩
  have all : OnBoard b P := fun i => ⟨_,b.shifted M audit run i⟩
  obtain ⟨i,h,cost⟩ := outside_time b base no audit center all S small
  obtain ⟨f,t,price,path,halt,out⟩ := run (pair b.page (b.codes i).encode)
  rw [pair_length,(b.single i).1] at price
  rw [b.forced audit i] at out
  have eq : P.depth (b.codes i).encode=t-(2*b.page.length+3) := Needle.shifted_depth M b.page path halt out
  rw [eq] at cost
  exact ⟨i,h,t,f,path,halt,out,price,by omega⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.strict_count
#print axioms CoastlineQ.Own.Cube.outside_time
#print axioms CoastlineQ.Own.Cube.actual

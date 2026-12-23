import FWSquareMask
import FWSquareInfo

/-! The same cardinality can encode a choice among unrelated masks,
    but the actual clock masks are nested. On this chain the total alone
    determines the entire credit. -/
namespace FinalWeave.SquareMask
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Record Process)
open PNP.Replay (Slot Square)
open PNP.Weaving (Supply)
open Pairs (Input)
open SquareInfo (Recover Locate)
open scoped Classical
noncomputable section
variable {E j l n b u : ℕ} {p z : Bits} {F H : Bits → Bits} {T : Finset Bits}
    {m : Cube.Machines} {q : Process m} {A : TM j} {B : Port.Board E}

theorem total_iff (wide : 0<E) (S U : Finset (Slot E)) :
    total S=total U ↔ S.card=U.card := by
  rw [square_total,square_total]
  have two : 1<(2:ℝ)^E := one_lt_pow₀ (by norm_num) wide.ne'
  have nz : 4*((2:ℝ)^E-1)≠0 := by positivity
  constructor
  · intro eq
    have sq := mul_left_cancel₀ nz eq
    have same : (S.card:ℝ)=(U.card:ℝ) := by
      nlinarith [show 0≤(S.card:ℝ) by positivity,show 0≤(U.card:ℝ) by positivity]
    exact_mod_cast same
  intro eq
  rw [eq]

theorem scalar_iff (S : Finset (Slot E)) :
    (∃ c : ℝ, ∀ i j, credit S i j=c) ↔ S=∅ ∨ S=Finset.univ := by
  constructor
  · rintro ⟨c,same⟩
    by_cases empty : S=∅
    · exact .inl empty
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    right
    apply Finset.eq_univ_of_forall
    intro j
    by_contra no
    have eq := (same i j).trans (same j j).symm
    have nz : (0:ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
    simp [credit,flag,hi,no,nz.ne'] at eq
  rintro (empty|full)
  · subst S
    exact ⟨0,by simp [credit,flag]⟩
  subst S
  exact ⟨4*((2:ℝ)^E-1),by simp [credit,flag]⟩

variable (r : Record q A l B)

theorem smaller {t v : ℕ} (le : t≤v) : Press.opened r v ⊆ Press.opened r t :=
  fun i hi => (Press.time_iff r t i).mpr (le.trans ((Press.time_iff r v i).mp hi))

theorem on_chain (wide : 0<E) (t v : ℕ) :
    total (Press.opened r t)=total (Press.opened r v) ↔
      Press.opened r t=Press.opened r v := by
  rw [total_iff wide]
  constructor
  · intro eq
    rcases le_total t v with a|a
    · exact (Finset.eq_of_subset_of_card_le (smaller r a) eq.le).symm
    exact Finset.eq_of_subset_of_card_le (smaller r a) eq.ge
  exact congrArg Finset.card

theorem odd_step (i : Slot E) :
    let old := Press.opened r (r.clock i+2)
    let next := Press.opened r (r.clock i+1)
    total next-total old = 4*((2:ℝ)^E-1)*(2*(old.card:ℝ)+1) := by
  intro old next
  obtain ⟨step,fresh⟩ := Press.one_step r i
  have size : next.card = old.card+1 := by
    change (Press.opened r (r.clock i+1)).card=_
    rw [step,Finset.card_insert_of_notMem fresh]
  rw [square_total,square_total,size,Nat.cast_add,Nat.cast_one]
  ring

theorem distinguishes (wide : 0<E) :
    Function.Injective (fun i => total (Press.opened r (r.clock i+1))) := by
  intro i j eq
  have same := (on_chain r wide _ _).mp eq
  have atSelf (k : Slot E) : k ∈ Press.opened r (r.clock k+1) :=
    (Press.time_iff ..).mpr le_rfl
  have a := atSelf i
  have b := atSelf j
  rw [same] at a
  rw [←same] at b
  rw [Press.time_iff] at a b
  exact r.injective (by omega)

theorem fixed_size (times : Fin n → ℕ) (k : ℕ)
    (uniform : ∀ i, (Press.opened r (times i)).card=k)
    (a : Trail.Final F H p n T) (hn : 0<n) :
    Locate F H p T (fun i => credit (Press.opened r (times i))) b ↔ n≤2^b := by
  let U := fun i => Press.opened r (times i)
  have same (i j : Fin n) : U i=U j := by
    have eq := (uniform i).trans (uniform j).symm
    rcases le_total (times i) (times j) with le|le
    · exact (Finset.eq_of_subset_of_card_le (smaller r le) eq.le).symm
    exact Finset.eq_of_subset_of_card_le (smaller r le) eq.ge
  let obs := fun i => credit (U i)
  rw [SquareInfo.locate a hn]
  constructor
  · intro law
    let j : Fin n := ⟨0,hn⟩
    have all : SquareInfo.fibre obs (obs j)=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      exact (SquareInfo.inside ..).mpr (congrArg credit (same i j))
    have cap : (SquareInfo.fibre obs (obs j)).card ≤ 2^b := law _
    rwa [all,Finset.card_univ,Fintype.card_fin] at cap
  intro bound w
  exact (Finset.card_le_univ _).trans (by simpa using bound)

theorem actual_price (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (S : Finset (Slot (3*u))) (dir : Bool) (inj : Function.Injective f)
    (yes : z∈SAT.language) :
    let run := Press.replay s P z f S dir
    run.Zhat-run.F=(start S).seed ∧
    ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=run ∧
      ∀ k, w.precise k ∧ w.first.price k=k*S.card ∧
        w.second.price k=k*Sᶜ.card ∧ w.charge k=k*2^(3*u) := by
  intro run
  have eq := (Press.run_total s P z f S dir).trans (Press.observed s P z f S dir inj yes)
  obtain ⟨w,h,_,_,_,_,all⟩ := Press.recover_mask s run S eq
  exact ⟨eq,w,h,all⟩

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.total_iff
#print axioms FinalWeave.SquareMask.scalar_iff
#print axioms FinalWeave.SquareMask.on_chain
#print axioms FinalWeave.SquareMask.odd_step
#print axioms FinalWeave.SquareMask.distinguishes
#print axioms FinalWeave.SquareMask.fixed_size
#print axioms FinalWeave.SquareMask.actual_price

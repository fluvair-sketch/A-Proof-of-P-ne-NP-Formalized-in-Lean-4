import FWSourceLast
import FWSourceShift

/-! One machine, one native page at each large scale, one ordered
    prefix of actual codes and one reporting map. Only the observation
    given to the decoder changes. No open P vs NP module is imported. -/
namespace FinalWeave.SourceView
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube (forcedSet)
open CoastlineQ.Own.Cube.Bundle (Record Process Output)
open Feedback.Native (defend)
open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open Pairs (Input)
open SquareMask (Idx)
open scoped Classical
noncomputable section
variable {E u a j l n : ℕ} {m : Cube.Machines} {q : Process m} {p : Bits}
    {B : Port.Board E} {T : Finset Bits} {R : Bits → Bits}

def Prices (s : Supply) (P : Pairs p (3*u)) (f : Slot (3*u) → Input (3*u))
    (R : Bits → Bits) :=
  ∀ S dir, ∃ w : PNP.ArithmeticTransfer.Joint s u,
    (∀ k, w.precise k ∧ w.charge k=k*2^(3*u)) ∧
    ∀ c : Bits, c.length≤p.length^3 →
      w.run=Press.replay s P (R (Complexity.pair p c)) f S dir

theorem prices (s : Supply) (P : Pairs p (3*u)) (f : Slot (3*u) → Input (3*u))
    (src : Press.SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) (bad : p∉Shore.Q) :
    Prices s P f R := by
  intro S dir
  have fail (c : Bits) (low : c.length≤p.length^3) : ¬Crossing.Full p c :=
    fun full => bad ((Shore.original _).mpr ⟨valid,c,low,full.2⟩)
  have sat := (Press.source_iff src valid).mpr (fail [] (Nat.zero_le _))
  let run := Press.replay s P (R (Complexity.pair p [])) f S dir
  have mask := (Press.run_total s P _ f S dir).trans (Press.observed s P _ f S dir inj sat)
  obtain ⟨w,eq,_,_,_,_,bill⟩ := Press.recover_mask s run S mask
  exact ⟨w,fun k => ⟨(bill k).1,(bill k).2.2.2⟩,fun c low =>
    eq.trans (LastStep.same_run s P f inj sat ((Press.source_iff src valid).mpr
      (fail c low)) S dir dir)⟩

def Witness (s : Supply) (q : Process m) (p : Bits) (u n a : ℕ)
    (B : Port.Board (3*u)) (l : ℕ) (r : Record q m.A l B)
    (P : Pairs p (3*u)) (f : Slot (3*u) → Input (3*u)) (R : Bits → Bits) :=
  let E := 3*u
  let V := view s P f R
  let old : Idx E → Bits := SourcePanel.code q p
  let obs := fun i => V (old i)
  let target : Idx E → Bits := actualTarget q p
  let last := SourcePanel.lastCode q p n
  (∀ c d : Bits, c.length≤p.length^3 → d.length≤p.length^3 → V c=V d) ∧
  Prices s P f R ∧
  (∀ b, Solves target obs b ↔ 2*E≤b) ∧
  (∀ b, Cuts r target obs (2^a-1) b ↔ 2*E-a≤b) ∧
  (∀ b, Solves target obs b → (2^E)^2<2^a*2^b) ∧
  (∀ g : View E → Input (2^a-1), ¬Extra target obs (g ∘ obs) (2*E-a)) ∧
  no_zero r q p n a ∧
  pushed r (defend m.R.fn p) (2^a-1) (2*E-a) old last

theorem two_prices (s : Supply) (r : Record q m.A l B)
    (P : Pairs p E) (f : Slot E → Input E) (src : Press.SourceTest R)
    (valid : p∈Shore.dom) (bad : p∉Shore.Q) (inj : Function.Injective f)
    (panel : SourcePanel.Real q p n T E) (few : a≤E) (many : 2≤a) :
    let obs := fun i : Idx E => view s P f R (SourcePanel.code q p i)
    let target : Idx E → Bits := actualTarget q p
    (∀ b, Solves target obs b ↔ 2*E≤b) ∧
    (∀ b, Cuts r target obs (2^a-1) b ↔ 2*E-a≤b) ∧
    (∀ b, Solves target obs b → (2^E)^2<2^a*2^b) ∧
    (∀ g : View E → Input (2^a-1), ¬Extra target obs (g ∘ obs) (2*E-a)) ∧
    no_zero r q p n a ∧
    pushed r (defend m.R.fn p) (2^a-1) (2*E-a)
      (SourcePanel.code q p) (SourcePanel.lastCode q p n) := by
  intro obs target
  have fail (i : Idx E) : ¬Crossing.Full p (SourcePanel.code q p i) :=
    fun full => bad ((Shore.original _).mpr ⟨valid,_,(panel.fault i).1,full.2⟩)
  have same (i j) : obs i = obs j := common s P f inj src valid (fail i) (fail j)
  have unique : Function.Injective target := target_inj panel
  refine ⟨common_price unique same,cut_price r (by omega) few unique same,?_,
    fun g => cannot_factor (by omega) few unique same g,boundary panel r few many⟩
  intro b loc
  have high := (common_price unique same b).mp loc
  rw [←pow_mul,←pow_add]
  exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega)

theorem same_instance (s : Supply) :
    ∃ (m : Cube.Machines) (q : Process m) (R : Bits → Bits) (J a N : ℕ),
      R∈FP ∧ Press.SourceTest R ∧ 0<J ∧ 2≤a ∧ ∀ u≥N,
      ∃ (l n : ℕ) (B : Port.Board (3*u)) (T : Finset Bits)
        (r : Record q m.A l B) (P : Pairs B.page (3*u)) (f : Slot (3*u) → Input (3*u)),
        0<u ∧ a≤3*u ∧ Shore.real m.A l ∧ B.page=Shore.page m.A l ∧
        B.page.length=J*2^u ∧ Output m q B.page n T ∧
        (2^(3*u))^2<n ∧ B.page.length^6<2^a*n ∧
        SourcePanel.Real q B.page n T (3*u) ∧
        Witness s q B.page u n a B l r P f R := by
  obtain ⟨m,q,J,a,N,pos,many,instances⟩ := SourceShift.family s
  obtain ⟨R,fp,source,_⟩ := Press.reduce
  refine ⟨m,q,R,J,a,N,fp,source,pos,many,fun u hi => ?_⟩
  obtain ⟨l,n,B,T,wide,few,size,own,page,⟨r⟩,out,large,late,count⟩ := instances u hi
  have capacity : 2*(3*u) ≤ (forcedSet B.page).card := by
    have h : 3*u < 2^(3*u) := Nat.lt_two_pow_self
    nlinarith
  obtain ⟨P⟩ := pairs capacity
  let f := (Mask.enumeration (3*u)).symm
  have panel := SourcePanel.actual out B.valid large late
  have bad : B.page∉Shore.Q := by rw [page]; exact Shore.no own
  have fail (c : Bits) (fee : c.length≤B.page.length^3) :
      ¬Crossing.Full B.page c := fun full =>
    bad ((Shore.original _).mpr ⟨B.valid,c,fee,full.2⟩)
  exact ⟨l,n,B,T,r,P,f,wide,few,own,page,size,out,by omega,
    count.trans_lt (Nat.mul_lt_mul_of_pos_left late (Nat.two_pow_pos _)),panel,
    fun c d hc hd => common s P f f.injective source B.valid (fail c hc) (fail d hd),
    prices s P f source B.valid f.injective bad,
    two_prices s r P f source B.valid bad f.injective panel few many⟩

end
end FinalWeave.SourceView
#print axioms FinalWeave.SourceView.prices
#print axioms FinalWeave.SourceView.two_prices
#print axioms FinalWeave.SourceView.same_instance

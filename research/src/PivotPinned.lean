import PivotPair

/-! At most three actual previous checks suffice to identify the
two complementary targets on every candidate of arbitrary length.
The equivalence does not use failure of the entire prefix. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Tickets (two)
open CoastlineQ.NativeJoin (prior_at heads_available Old heads letters)
open Verdict (pack rule)
open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactDomain_own fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k pad j t H : ℕ} {D : TM k} {P : Packet} {r y c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
variable {F : Verdict.Rule P.D.toTM} {b : Bool}
open CoastlineQ.NativeJoin (Loc)
open Finset
variable {U B E S T : Finset Bits} {z y₂ : Bool → Bits} {p : Bits}

structure Linked (p : Bits) (B E : Finset Bits) (z : Bool → Bits) : Prop where
  short : E.card≤3
  base : E⊆B
  yes : fits p B
  fresh : ∀ b, z b∉B
  separate : Function.Injective z
  eq : ∀ c, holds p c E → ∀ i j, rawTest p c (z i)=[true] ↔ rawTest p c (z j)=[true]
  fail : ∀ c : Bits, c.length≤p.length^3 → holds p c B → ∀ b, rawTest p c (z b)≠[true]

variable {m : Meta (pack D pad).D.toTM.Q}
set_option maxHeartbeats 720000 in
theorem pins (h : real D pad) (l : rows (page D pad) U)
    (x : First (page D pad) U (order D pad) r)
    (w : Triple (pack D pad) (rule D) H r t m a v) :
    ∃ z y₂ : Bool → Bits, ∃ E, Linked (page D pad) (prior U (order D pad) r) E z ∧
      Function.Injective y₂ ∧ ∀ b, z b∈U ∧ y₂ b∈E ∧
      Twin (pack D pad) (rule D) H r t m v b (z b) (y₂ b) := by
  let p := page D pad
  let B := prior U (order D pad) r
  obtain ⟨z,y,i,j,f⟩ := together_false (Verdict.codec h) l x w
  obtain ⟨init,sz,y₀,k⟩ := single_init D 2 pad PNPBlueprint.FixedAlternation.NativeSafety.actualMeteredPhaseWord
  have g : Cut.ghost (pack D pad) (rule D) 0 r :=
    ⟨t,lt_of_le_of_lt (Nat.zero_le _) w.later,m,a,v,w.decoded,w.step,w.who,w.head,w.danger,w.outside⟩
  have u : weight (pack D pad) (rule D) init<weight (pack D pad) (rule D) r :=
    lt_of_eq_of_lt (zero y₀) (lt_trans Nat.zero_lt_one (timed.mp g))
  have m₀ : init ∈ B := mem_filter.mpr ⟨(l _).mpr sz,ordered (p:=page D pad) sz u⟩
  let E : Finset Bits := {init,y false,y true}
  have n₀ : init∈E := by simp [E]
  have n (b) : y b∈E := by cases b <;> simp [E]
  refine ⟨z,y,E,⟨?_,?_,x.fits_before,?_,i,?_,?_⟩,j,
    fun b => ⟨(f b).2.2.1,n b,(f b).1⟩⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))
  · exact insert_subset m₀ (insert_subset (f false).2.1 (singleton_subset_iff.mpr (f true).2.1))
  · intro b d
    exact (not_lt.mpr (f b).2.2.2.1) (mem_filter.mp d).2
  · intro c a b e
    have enc : ∃ C : RawCircuit, c=C.encode := k c (a init n₀)
    obtain ⟨C,rfl⟩ := enc
    have t (d) := mirror_iff (f d).1.data (f d).1.check
      ((Cut.worker D pad C _).mp (a _ (n d)))
    exact ((Cut.worker D pad C (z b)).trans (t b)).trans ((Cut.worker D pad C (z e)).trans (t e)).symm
  exact fun c s g b => ((f b).2.2.2.2 c ⟨s,g⟩).2

theorem repair (f : Linked p B E z) (e : c.length≤p.length^3)
    (u : rawTest p c (z b)=[true]) :
    ∃ s∈B, rawTest p c s≠[true] := by
  by_contra! k
  exact f.fail _ e k b u

theorem repair_single (v : p∈dom) (f : Linked p B E z) (b : Bool) :
    ∃ c : Bits, c.length≤p.length^3 ∧ rawTest p c (z b)=[true] ∧
      ∃ s∈B, rawTest p c s≠[true] := by
  obtain ⟨c,l,w⟩ := Cone.singleton v (z b)
  have t := w _ (mem_singleton_self _)
  exact ⟨c,l,t,repair f l t⟩

end
end KnotRoundTrip.Next.Shore.Pivot

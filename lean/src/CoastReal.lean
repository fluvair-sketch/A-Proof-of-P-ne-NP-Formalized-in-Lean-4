import CoastLiteral
import CoastPrint

/-! On a real negative run, unbounded exact lookup works on
every original row. For any requested set of K actual decoded
or undecodable bit strings, one serialized RawCircuit suffices.
This is a simultaneous finite fit, not yet a global short code. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}

variable {c f : Cfg 1 raw.toTM.Q} {state : ℕ → Option raw.toTM.Q}

def snapshot (raw : TMDesc) (w : ℕ) (c : Cfg 1 raw.toTM.Q) (x : Bits) :=
  decide (∃ (t : ℕ) (m : Meta raw.toTM.Q) (a : Addr) (v : Ink),
    NativeFits w t m a ∧ query raw w t m a v=x ∧ ActualTraceInv raw.toTM c t m a v)

theorem recovers (l : raw.w<w) (m : Meta raw.toTM.Q) (a : Addr) (v : Ink)
    (h : NativeFits w t m a) :
    applyAt raw w (snapshot raw w c) t m a v=true ↔ ActualTraceInv raw.toTM c t m a v := by
  rw [applyAt,snapshot,decide_eq_true_iff]
  constructor
  · rintro ⟨s,n,b,u,k,e,hv⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := injective l k h e
    exact hv
  exact fun v0 => ⟨t,m,a,v,h,rfl,v0⟩

structure Negative (raw : TMDesc) (w d : ℕ) (c : Cfg 1 raw.toTM.Q) : Prop where
  stateFits : raw.w<w
  space : ∃ B, metaAtMost B (viewMeta c) ∧ B+d<2^w
  trace : ∃ T f, raw.toTM.reachesIn T c f ∧ raw.toTM.halted f ∧ f.output.cells 1≠Γ.one

theorem reference (h : Negative raw w d c) (state : ℕ → Option raw.toTM.Q) (r : Bits) :
    check raw w d c state (snapshot raw w c) r=true := by
  obtain ⟨B,x,u⟩ := h.space
  obtain ⟨T,f,v,s,p⟩ := h.trace
  exact indexedTrace_all_raw_tests raw.toTM c f B d T w state _ (by decide : 0<2) x u v s p
    (fun _ => recovers h.stateFits) r

def clears (raw : TMDesc) (w d : ℕ) (c : Cfg 1 raw.toTM.Q) (state : ℕ → Option raw.toTM.Q)
    (C : RawCircuit) (r : Bits) :=
  testTrialBits raw.toTM c d w state (invariantOfCode (k:=2) raw w C) r=true

theorem finite (h : Negative raw w d c) (state : ℕ → Option raw.toTM.Q)
    (S : Finset Bits) {K : ℕ} (k : 0<K) (size : S.card≤K) :
    ∃ C : RawCircuit, C.WellFormed (width w) ∧ C.encode.length≤Table.charge (width w) K ∧
      ∀ r∈S, clears raw w d c state C r := by
  let R := snapshot raw w c
  choose g l p using fun r => one_row r (reference h state r)
  have f : ∀ x∈S.image g, x.length=width w := by
    intro x t;obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp t;exact l _
  obtain ⟨C,u,v,q⟩ := Table.fit _ (by unfold width;omega) _ R f
    (Finset.card_image_le.trans size) k
  refine ⟨C,u,v,fun r t => ?_⟩
  let A : Bits → Bool := fun y => (C.eval? y).getD false
  have s : A (g r)=R (g r) := by simp only [A,q _ (Finset.mem_image_of_mem _ t),Option.getD_some]
  exact p r A s
end
end KnotRoundTrip.Next.Coast.Native

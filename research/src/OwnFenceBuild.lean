import OwnFenceStep
import OwnStartBand
import OwnAuthorTableData
import OwnBackTree

/-! The new guard uses the tested circuit unchanged as a conjunct.
The price of the clock bound, finite control, delayed origin and
marker policy is linear in the number of input bits. -/
namespace CoastlineQ.Own.Fence
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Backward
open NativeJoin (meet)
open scoped Classical
noncomputable section

variable {P : Packet} {b L d r : ℕ} {ok : P.D.toTM.Q → ℕ → Prop}
    {emit : P.D.toTM.Q → Prop} {C D G : RawCircuit}

theorem close (law : Law P b r ok emit)
    (base : Basis P b d r ok (inv P D) (inv P C))
    (read : Read P b L d r ok (inv P G))
    (positive : 0<d) (initial : metaAtMost L (viewMeta P.cfg))
    (room : L+P.d<2^P.w) (none : ¬Source P d r emit C) :
    closed P (meet (inv P D) (inv P G)) := by
  intro z valid
  have inside := valid.2
  have org := base.inside z valid
  unfold Stop.interior at inside
  unfold testTrialBits at org ⊢
  cases dec : decodeTrialBits (k:=2) P.w P.state z with
  | none => rfl
  | some row =>
    rw [dec] at org inside
    cases row with
    | forbid => exact inside.elim
    | initial a =>
      simp only [testTrial] at org ⊢
      split
      · rename_i distinct
        rw [ite_eq_left distinct] at org
        have bounds : NativeFits P.w 0 (viewMeta P.cfg) a := by
          obtain ⟨i,u,o⟩ := initial
          exact ⟨Nat.two_pow_pos _,by omega,by omega,by omega,Stop.initialBound dec⟩
        exact (Bool.and_eq_true _ _).mpr ⟨org,(read _ _ _ _ bounds).mpr
          ⟨initial.2.1,fun h => False.elim (Nat.not_le_of_lt positive h)⟩⟩
      rfl
    | closure t m a v =>
      exact (Stop.transition _ _ _ _ _ _).mpr
        (preserve law base read (projects _ _) (projects _ _) room none valid dec)

theorem build (law : Law P b r ok emit)
    (base : Basis P b d r ok (inv P D) (inv P C))
    (wf : D.WellFormed (width P.w)) (fit : P.D.w<P.w) (pos : 0<b)
    (positive : 0<d) (initial : metaAtMost L (viewMeta P.cfg))
    (room : L+P.d<2^P.w) (none : ¬Source P d r emit C) :
    ∃ E : RawCircuit, candidate P E ∧ E.length≤D.length+fee P.D b*(P.w+1)+1 ∧
      ∀ t m a v, NativeFits P.w t m a → inv P E t m a v=true → policy ok b L d r t m a v := by
  obtain ⟨G,g,size,read⟩ := print P.D ok b L d r pos fit
  obtain ⟨E,e,k,mix⟩ := merge (P:=P) wf g
  refine ⟨E,⟨e,?_⟩,by omega,?_⟩
  · rw [mix];exact close law base read positive initial room none
  intro t m a v exactH hit
  rw [mix,meet,Bool.and_eq_true] at hit
  exact (read t m a v exactH).mp hit.2

variable {j : ℕ} (A : TM j) (x : Qualified A)

abbrev Issued (C : RawCircuit) :=
  Source (packet A x) (Enter.delay A x) (verdictAddr j) (Author.emits A) C

def Entry :=
  ∃ z, (machine A).toTM.reachesIn (Enter.delay A x) (packet A x).cfg z ∧
    Author.ok A z.state ((z.work 0).head%Author.block j) ∧
    (z.work 0).cells (verdictAddr j)≠Γ.one

theorem install (active : Entry A x) (cand : candidate (packet A x) C)
    {H E : RawCircuit}
    (stable : candidate (packet A x) E) (checkpoint : StartBand.guards A x E)
    (wf : H.WellFormed (width (packet A x).w))
    (filter : measured (packet A x) (zones A) false (inv (packet A x) H)) :
    ∃ Y, Y.WellFormed (width (packet A x).w) ∧ Y.length≤C.length+E.length+H.length+2 ∧
      Basis (packet A x) (Author.block j) (Enter.delay A x) (verdictAddr j)
        (Author.ok A) (inv (packet A x) Y) (inv (packet A x) C) := by
  obtain ⟨D,d,k,h⟩ := merge (P:=packet A x) cand.1 stable.1
  obtain ⟨Y,y,t,v⟩ := merge (P:=packet A x) d wf
  refine ⟨Y,y,by omega,?_⟩
  rw [v,h]
  refine ⟨?_,?_,?_,?_⟩
  · exact both (laws A) (Own.start A x) (entry A x.val) filter
      (Nat.zero_lt_of_lt (Own.legal A x).1.fit) (intersection cand.2 stable.2) (by simp)
  · intro i m a z p
    simp only [meet,Bool.and_eq_true] at p
    exact p.1.1
  · intro i m a z b p l e
    simp only [meet,Bool.and_eq_true] at p
    have valid := ((direct filter b).mp p.2).2.2.1 l
    rw [e,index] at valid
    exact valid
  obtain ⟨f,run,seen,off⟩ := active
  intro m a v fit hit
  simp only [meet,Bool.and_eq_true] at hit
  obtain ⟨eq,g⟩ := checkpoint f run m a v fit hit.1.2
  rw [eq]
  exact ⟨seen,fun i l => (g i l).symm ▸ off⟩

end
end CoastlineQ.Own.Fence
#print axioms CoastlineQ.Own.Fence.close
#print axioms CoastlineQ.Own.Fence.install

import Backward
import OwnExponential

/-! A common backward proof, not one proof for each candidate.
The choice of an old row and all of its old pairs precedes the
choice of a circuit. Individual tests may differ at every node. -/
namespace CoastlineQ.Own.AllBack
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

variable {P : Packet} {S T : Set Bits} {R : ℕ → Bits → Prop} {k h b : ℕ}
  {z : Bits} {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}

def jointly (P : Packet) (b : ℕ) : Set Bits := {z | ∀ C,
  candidate P C → tally C≤b → z∈allowed C}

def typed (P : Packet) (z : Bits) :=
  ∃ (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink), z=query P.D P.w t m a v

theorem revise (h : prior (view P S) t m a v=true)
    (keep : ∀ f : Fin 2 → Fin 2 ⊕ Bool, distinctB (fun i => extendAddr m a (f i))=true →
      let u := query P.D P.w t m (fun i => extendAddr m a (f i)) (fun i => v (f i))
      u∈S → u∈T) :
    prior (view P T) t m a v=true := by
  rw [prior,testAllKeep_iff] at h ⊢
  intro f g
  have old := h f g
  dsimp only at old ⊢
  split
  · rename_i d
    rw [ite_eq_left d] at old
    exact (see P T _ _ _ _).mpr (keep _ d ((see P S _ _ _ _).mp old))
  rfl

theorem increase (h : S⊆T) (act : Forced P S z) : Forced P T z := by
  cases act with
  | seed r a s e d => exact .seed r a s e d
  | step r t m a v s e run old =>
    exact .step r t m a v s e run (revise old (fun _ _ p => h p))

theorem descend (base : closed P (view P S)) (k : ℕ) : layer P S k⊆S := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro u a
    exact (closure P S).mp base u (increase ih a)

theorem joint_closed (P : Packet) (b : ℕ) : closed P (view P (jointly P b)) := by
  apply (closure _ _).mpr
  intro z step C ok small
  have h : closed P (view P (allowed C)) := by rw [encoded];exact ok.2
  exact (closure _ _).mp h _ (increase (S:=jointly P b) (fun _ g => g _ ok small) step)

theorem transfer (base : closed P (view P S)) (loc : follows P S R)
    (cover : ∀ z, R 0 z → z∈S → z∈T)
    (near : R k z) (h : z∈layer P S k) : z∈layer P T k := by
  induction k generalizing z with
  | zero => exact cover z near h
  | succ k ih =>
    change Forced P (layer P S k) z at h
    change Forced P (layer P T k) z
    cases h with
    | seed r a ok dec d => exact .seed r a ok dec d
    | step r t m a v ok dec act old =>
      have full := revise (T:=S) old (fun _ _ h => descend base k h)
      have before := loc k r t m a v ok dec act full near
      exact .step r t m a v ok dec act (revise old (fun f d w => ih (before f d) w))

/-- Select one counterexample per fact. The number of raw
circuits being quantified over has no effect on this price. -/
theorem pool {D : RawCircuit} (start : candidate P D) (U : Finset Bits) (b : ℕ) :
    ∃ G : RawCircuit, candidate P G ∧ G.length≤D.length+U.card*b ∧
      (∀ t m a v, inv P G t m a v=true → inv P D t m a v=true) ∧
      ∀ z∈U, typed P z → z∈allowed G → z∈jointly P b := by
  let F := U.filter fun z => z∉jointly P b
  have pick (z : Bits) : ∃ C, z∈F → candidate P C ∧ tally C≤b ∧ z∉allowed C := by
    by_cases m : z∈F
    · have bad : ¬∀ C, candidate P C → tally C≤b → z∈allowed C :=
        (Finset.mem_filter.mp m).2
      push Not at bad
      obtain ⟨C,g⟩ := bad
      exact ⟨C,fun _ => g⟩
    exact ⟨[],fun h => (m h).elim⟩
  choose C cert using pick
  obtain ⟨G,g,l,result⟩ := fuse_many start F C (fun z m => (cert z m).1)
  have charged : (∑ z∈F, tally (C z))≤U.card*b := by
    apply (Finset.sum_le_sum (g:=fun _ => b) (fun z m => (cert z m).2.1)).trans
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  refine ⟨G,g,l.trans (Nat.add_le_add_left charged _),
    fun t m a v w => ((result t m a v).mp w).1,?_⟩
  intro z u queryAt keep
  by_contra no
  have bad : z∈F := Finset.mem_filter.mpr ⟨u,no⟩
  obtain ⟨t,m,a,v,rfl⟩ := queryAt
  exact (cert _ bad).2.2 (((result t m a v).mp keep).2 _ bad)

end
end CoastlineQ.Own.AllBack
#print axioms CoastlineQ.Own.AllBack.joint_closed
#print axioms CoastlineQ.Own.AllBack.transfer
#print axioms CoastlineQ.Own.AllBack.pool

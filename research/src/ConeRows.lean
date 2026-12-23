import ShoreLink

/-! The intrinsic row complex is conical for every packet,
independently of P versus NP. This uses the literal row grammar.
No observation is discarded, including the unused tag 11. -/
namespace KnotRoundTrip.Next.Shore.Cone
open Complexity Finset
open scoped Classical
noncomputable section
variable {p r x : Bits} {n : ℕ} {S T U : Finset Bits} {F : Family}

open PNPBlueprint.FixedAlternation.NativeSafety

def silent (p x : Bits) := ∀ c, rawTest p c x=[true]
def tip (p : Bits) := true::true::List.replicate (Shore.width p-2) false
def allRows (p : Bits) := Coast.Native.words (Shore.width p)
theorem member : r∈allRows p ↔ r.length=Shore.width p := Coast.Native.words_iff _ _
theorem ignores (p c r : Bits) : rawTest p c (true::true::r)=[true] := by
  have s : slotSlice (true::true::r) 0 2=[true,true] := rfl
  unfold rawTest uniformCompactWorker virtualTrialDispatcher
  simp only [pairFst_pair,pairSnd_pair,rawInitTagOK,rawStepTagOK,rawForbidTagOK,s]
  simp
theorem at_least (w : ℕ) : 2≤trialBitLength 2 w := by unfold trialBitLength;omega
theorem two (n : ℕ) (v : 2≤n) : (true::true::List.replicate (n-2) false).length=n := by
  rw [List.length_cons,List.length_cons,List.length_replicate];omega
theorem long (p : Bits) : 2≤Shore.width p := by
  simp only [Shore.width,uniformCompactRowLength]
  apply at_least
theorem apex (p : Bits) : tip p∈allRows p ∧ silent p (tip p) := by
  constructor
  · rw [member,tip];exact two _ (long p)
  unfold silent tip
  exact fun c => ignores p c _
theorem insert_tip (q : silent p x) (e : fits p T) : fits p (insert x T) := by
  obtain ⟨c,l,t⟩ := e
  refine ⟨c,l,fun r u => ?_⟩
  rcases mem_insert.mp u with rfl|h
  · exact q _
  exact t _ h

theorem missing (h : Obstruction p S) (q : silent p x) : x∉S := by
  intro g
  have e : S.erase x≠S := fun k => notMem_erase x S (k.symm ▸ g)
  have u := insert_tip q ((h.missing _ (erase_subset _ _)).mpr e)
  rw [insert_erase g] at u
  exact (h.missing _ (Finset.Subset.refl _)).mp u rfl

end
end KnotRoundTrip.Next.Shore.Cone

import CrossingScan

/-! Equal-length opposite completions disappear inside the fixed description prefix. Every well-formed Q packet must have a last 1 in the second field. Thus nothing about a separate tape, or a hidden original board, is needed. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
open PNPBlueprint.FixedAlternation.NativeSafety
theorem as_self (pfx : header M <+: z) (good : z∈Shore.Q) :
    ∃ y, z=Cylinder.code M y := by
  obtain ⟨s,r⟩ := pfx
  have e : z=pair (Cylinder.desc M) s := r.symm
  have dom : uniformCompactDomain z := ((Shore.original _).mp good).1
  have last := dom.2.2.2.1
  rw [e,pairSnd_pair] at last
  cases h : s.reverse with
  | nil => rw [h] at last;contradiction
  | cons b u =>
    rw [h] at last
    change b=true at last
    subst b
    have a := congrArg List.reverse h
    rw [List.reverse_reverse,List.reverse_cons] at a
    exact ⟨u.reverse,by rw [e,a];rfl⟩

theorem own (d : M.DecidesInTime Shore.Q T) (w : BigO T (·^a)) :
    ∃ N, ∀ z : Bits, header M <+: z → N≤z.length → z∉Shore.Q := by
  obtain ⟨H,h⟩ := Shore.cofinal d w
  let m := (H+(Cylinder.desc M).length).size
  refine ⟨Cylinder.overhead M+m,fun z e k t => ?_⟩
  obtain ⟨y,r⟩ := as_self e t
  rw [r,Cylinder.size] at k
  obtain ⟨i,b,f⟩ := Cylinder.page M H y (show m≤y.length by omega)
  exact Shore.no (h i b).1 (f.symm ▸ (r ▸ t : Cylinder.code M y ∈ Shore.Q))

def depth (z : Bits) := Depth.depth (fun _ => True) Shore.Q z
def rival (M : TM j) (z : Bits) := Depth.net (fun _ => True) Shore.Q z M
theorem safe_head (M : TM j) (r : header M <+: x)
    (no : ∀ y : Bits, header M <+: y → y.length=x.length → y∉Shore.Q) :
    depth x≤(header M).length := by
  apply le_of_not_gt
  intro g
  obtain ⟨y,⟨_,s,v⟩,u⟩ := (Depth.criterion (fun _ => True) Shore.Q x _).mpr g
  have h := no x r rfl
  obtain ⟨q,w⟩ := r
  have k := no y (Tail.prefix_word w.symm s u) s
  exact v (iff_of_false h k)

theorem common_cut (d : M.DecidesInTime Shore.Q T) (w : BigO T (·^a)) :
    ∃ B N, ∀ z : Bits, header M <+: z → N≤z.length →
      z∉Shore.Q ∧ depth z≤(header M).length ∧
      samePast M (header M) z B ∧ arrival M z ((header M).length+1) B ∧
      (∀ t≥B, ¬rival M z t) := by
  obtain ⟨B,f⟩ := common_time d
  obtain ⟨N,k⟩ := own d w
  refine ⟨B,N,fun z a h => ?_⟩
  have e := safe_head M a (fun y q v => k y q (h.trans_eq v.symm))
  obtain ⟨s,r⟩ := f z a
  refine ⟨k _ a h,e,s,r,fun t l p => ?_⟩
  obtain ⟨y,j,u⟩ := p
  have time : rival M z B := ⟨y,j,move M z y l u⟩
  have step : (header M).length+1<depth z := (Depth.at_gate _ _ _ M r).mp time
  omega

end
end KnotRoundTrip.Next.Crossing

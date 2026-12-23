import OwnSharp
import ThirdTailParse

/-! The horizontal net on the owner's literal cylinder. Every correct decider must inspect the first blank after every word beginning with its own header. No polynomial clock is needed for this part: an uninspected extension would inherit the same halt at a fixed time, contrary to the original per-machine lower bound. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
def header (M : TM j) := delimit (Cylinder.desc M)
theorem head_length (M : TM j) :
    (header M).length+1=Cylinder.overhead M := by
  rw [header,delimit_length,Cylinder.overhead]
theorem with_header (M : TM j) (s : Bits) : Cylinder.code M s=header M++(s++[true]) := rfl

theorem late (h : M.DecidesInTime Shore.Q T) :
    ∃ K N, 0<K ∧ ∀ y : Bits, N≤y.length →
      ∀ t, M.halted (run M (Cylinder.code M y) t) →
      Size.width (Cylinder.code M y).length < K*t := by
  obtain ⟨K,N,H,p,f⟩ := Plain.pages M (Cylinder.alive M h)
  refine ⟨K,N+(H+(Cylinder.desc M).length).size,p,fun y l t v => ?_⟩
  obtain ⟨a,d,e⟩ := Cylinder.page M H y (by omega)
  have m := f _ d (by rw [e,Cylinder.size];omega)
  rw [e] at m
  obtain ⟨c,u,_,path,stop,yes,no⟩ := h (Cylinder.code M y)
  have ok : Cylinder.correct M (Cylinder.code M y) c := by
    refine ⟨yes,fun u => Classical.byContradiction fun b =>
      (by decide : Γ.one≠Γ.zero) (u.symm.trans (no b))⟩
  have le : u≤t := by
    obtain ⟨w,b,r,_⟩ := real M (Cylinder.code M y) t
    exact (M.reachesIn_le_halt path r v).trans b
  exact (m u c path stop ok).trans_le (Nat.mul_le_mul_left _ le)

theorem extension (h : M.DecidesInTime Shore.Q T) (r : header M <+: x) (t : ℕ) :
    ∃ z : Bits, x <+: z ∧ ¬M.halted (run M z t) := by
  obtain ⟨K,N,_,low⟩ := late h
  obtain ⟨s,rfl⟩ := r
  let v := s ++ List.replicate (N+K*t+1) false
  let z := Cylinder.code M v
  have k : N+K*t+1≤v.length := by simp [v]
  have a : z.length=Cylinder.overhead M+v.length := Cylinder.size M v
  refine ⟨z,⟨List.replicate (N+K*t+1) false++[true],?_⟩,fun e => ?_⟩
  · simp only [z,with_header,v,List.append_assoc]
  have b := low v (by omega) t e
  have u : 1≤Nat.sqrt z.length := Nat.le_sqrt.mpr (by omega)
  have m : z.length ≤ Size.width z.length := Nat.le_mul_of_pos_right _ u
  exact (Nat.not_lt_of_le (show K*t≤z.length by omega)) (m.trans_lt b)

theorem reaches {word : Bits} (h : M.DecidesInTime Shore.Q T) {m : ℕ} (p : 0<m)
    (r : header M <+: word) (l : m≤word.length+1) :
    ∃! t, arrival M word m t := by
  obtain ⟨c,t,_,path,halt,_⟩ := h word
  have stop : M.halted (run M word t) := by rw [run,sim M path];exact halt
  obtain ⟨z,⟨s,eq⟩,live⟩ := extension h r t
  have v : agrees word z (word.length+1) := common (u:=[]) (List.append_nil word).symm eq.symm rfl
  have ex : ∃ i, m≤pos M word i := by
    by_contra! u
    have w : samePast M word z t := shared v fun a _ => (u a).trans_le l
    have f : (run M word t).state=(run M z t).state := congrArg Prod.fst (local_eq M w)
    exact live (f.symm.trans stop)
  let i := Nat.find ex
  have b : m≤pos M word i := Nat.find_spec ex
  have y (k) (v : k < i) : pos M word k<m := lt_of_not_ge (Nat.find_min ex v)
  have q : pos M word i≤m := by
    cases u : i with
    | zero => exact p.le
    | succ k => exact (head_step M word k).trans (Nat.succ_le_of_lt (y k (by omega)))
  have hit : arrival M word m i := ⟨le_antisymm q b,y⟩
  exact ⟨_,hit,fun _ e => once e hit⟩

theorem common_time (h : M.DecidesInTime Shore.Q T) :
    ∃ t, ∀ x : Bits, header M <+: x →
      samePast M (header M) x t ∧ arrival M x ((header M).length+1) t := by
  obtain ⟨t,w,_⟩ := reaches h (Nat.succ_pos _) (show header M <+: header M from List.prefix_refl _) le_rfl
  refine ⟨t,fun x v => ?_⟩
  obtain ⟨s,e⟩ := v
  exact same_arrival w (common (u:=[]) (List.append_nil _).symm e.symm rfl)

end
end KnotRoundTrip.Next.Crossing

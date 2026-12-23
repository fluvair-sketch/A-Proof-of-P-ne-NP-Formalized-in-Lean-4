import VLPreamble

/-! The very same static address obstruction holds unconditionally
for the P control. The extra header is fixed while the independent
conflict bits vary. It never encodes the satisfiability bit. -/
namespace VerifierLift.Control
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables VerifierLift.Hybrid
open DefectTensor (Axis)
open Parity (F Aff)
open Sparse (Controls instanceC lengthAt rawWord raw_length accepted project exact_syntax)
variable {n r L q k : ℕ}

def hint (s : Axis n) : Word := false :: List.ofFn s
def trial (s : Axis n) (v : Controls r) := label (hint s) (instanceC s v)

theorem len_trial (s : Axis n) (v : Controls r) :
    (trial s v).length = n*n + 29*n + 28 + 14*r := by
  rw [trial,total_len,hint,List.length_cons,List.length_ofFn]
  have h := raw_length s v
  unfold rawWord lengthAt at h
  omega

theorem trial_yes (s : Axis n) (v : Controls r) :
    trial s v ∈ easy ↔ v = 0 := by
  constructor
  · intro h
    have valid := ((witness_iff (exact_syntax s v) (hint s) (guess (trial s v))).mp h).2
    exact ((accepted _ _ _).mp valid).2.2
  · intro zero
    let w := read (trial s v) 0
    have gets (j : ℕ) (hj : j < n+1) :
        Assignment.get w j = Assignment.get (hint s) j := by
      have ht : j < (hint s).length := by simpa [hint] using hj
      simpa only [w,trial,List.length_nil,List.nil_append,List.append_nil] using
        reading [] (hint s) [] (instanceC s v) ht
    have z : Assignment.get w 0 = false := gets _ (by omega)
    have addr : project n w = s := by
      funext i
      rw [project,gets _ (by omega)]
      simp [hint,Assignment.get]
    apply success (i:=0) (Nat.zero_le _)
    exact (witness_iff (exact_syntax s v) (hint s) w).mpr
      ⟨by simp [w,read,trial],(accepted _ _ _).mpr ⟨z,addr,zero⟩⟩

theorem trial_same (s : Axis n) (v : Controls r) :
    tensor (feasible (trial s v)) = Source.allSlices (trial s v) ∧
      ∀ L, row L (trial s v) = tab L (trial s v) := by
  apply same
  intro sat
  obtain ⟨w,ok⟩ := (ThreeSAT.mem_language_iff_witness _).mp sat
  have valid := ((witness_iff (exact_syntax s v) (hint s) w).mp ok).2
  exact (trial_yes s v).mpr (((accepted _ _ _).mp valid).2.2)

theorem trial_aff (s : Axis n) (r L : ℕ) :
    Aff (fun v : Controls r => tape L (trial s v)) := by
  refine to_tape (f:=fun v : Controls r => trial s v) ?_
    (fun v => (len_trial s v).trans (len_trial s _).symm) L
  have e : (fun v : Controls r => trial s v) = fun v => prefixCode (hint s) ++
      (CNF.encode [Public.force 0 false] ++ ((Sparse.header s).encode ++ (Sparse.bumps v).encode)) := by
    funext v
    rw [trial,joined,instanceC,CNF.encode_append,CNF.encode_append]
  rw [e]
  exact join (fixed _) (join (fixed _) (join (fixed _) (Sparse.vary _) (fun _ => rfl))
    (fun _ => rfl)) (fun _ => rfl)

theorem trial_hidden {A : Finset (Index L)} (small : A.card < 2^n) :
    ∃ s : Axis n, ∀ r (v : Controls r), feed A (trial s v) = (0,tape L (trial s v)) := by
  let seen := A.image fun w => project n w.val
  have lt : seen.card < (Finset.univ : Finset (Axis n)).card := by
    rw [Finset.card_univ,DefectTensor.axis_size]
    exact Finset.card_image_le.trans_lt small
  obtain ⟨s,_,absent⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  refine ⟨s,fun r v => Prod.ext ?_ rfl⟩
  funext w
  have no : ¬ allow (trial s v) w.val.val := by
    intro ok
    have valid := ((witness_iff (exact_syntax s v) (hint s) w.val.val).mp ok.2).2
    exact absent (Finset.mem_image.mpr ⟨_,w.property,((accepted _ _ _).mp valid).2.1⟩)
  simp [feed,row,no]

theorem required (hq : 15 ≤ q) {A : Finset (Index L)} (sol : Charge A q k)
    (budget : n*n + 29*n + 14*k + 56 ≤ L) : 2^n ≤ A.card := by
  by_contra! small
  obtain ⟨s,h⟩ := trial_hidden small
  obtain ⟨f,hf,ok⟩ := sol
  let e : Controls (k+2) → Sparse.Input A := fun v => (0,tape L (trial s v))
  have he : Aff e := by
    intro u v
    apply Prod.ext
    · simp [e]
    · exact trial_aff s _ L u v
  have comp : Parity.Computes k (fun x => f x + 1) := by
    obtain ⟨m,le,G,b,g⟩ := hf
    exact ⟨m,le,G,b,.plus g (.const 1)⟩
  have detect (v : Controls (k+2)) : f (e v)+1 = 0 ↔ v = 0 := by
    have hit := ok (trial s v) (by rw [len_trial];omega)
    rw [(solved hq).1,h,trial_yes] at hit
    exact ((by decide : ∀ a : F, a+1=0 ↔ a≠0) (f (e v))).trans hit
  have bound := Parity.cube he comp detect
  rw [Fintype.card_fin] at bound
  omega

end
end VerifierLift.Control

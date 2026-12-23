import ResidueCheck
import SafeDepth
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Lift a finite residue check to every pair of unbounded natural
parameters. The modulus may stop at a different depth for each pair.
No decidability or search assumption about live prefixes is used. -/
namespace BarrierRoundTrip.Residue

private theorem children (x j : ℕ) :
    x % 2^(j+1) = x % 2^j ∨ x % 2^(j+1) = x % 2^j + 2^j := by
  rw [pow_succ]
  have eq := Nat.mod_add_div (x % (2^j*2)) (2^j)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at eq
  rcases Nat.mod_two_eq_zero_or_one (x / 2^j) with h|h
  · exact Or.inl (by simpa [h] using eq.symm)
  · exact Or.inr (by simpa [h] using eq.symm)

private theorem descend (x v n k : ℕ) (proof : cover n k (x%2^k) (v%2^k) = true) :
    ∃ l ≤ k+n, search l (x%2^l) (v%2^l) = true := by
  induction n generalizing k with
  | zero => exact ⟨k,le_rfl,proof⟩
  | succ n ih =>
    rw [cover,Bool.or_eq_true] at proof
    rcases proof with done|branches
    · exact ⟨k,by omega,done⟩
    simp only [Bool.and_eq_true] at branches
    have next : cover n (k+1) (x%2^(k+1)) (v%2^(k+1)) = true := by
      rcases children x k with a|a <;> rcases children v k with b|b <;>
        rw [a,b] <;> tauto
    obtain ⟨l,le,ok⟩ := ih (k+1) next
    exact ⟨l,by omega,ok⟩

theorem stage (x v : ℕ) :
    ∃ l, 1 ≤ l ∧ l ≤ 11 ∧ ∃ d, d % 2 = (v % 2^l) % 2 ∧ fits l (x%2^l) (v%2^l) d = true := by
  obtain ⟨l,le,found⟩ := descend x v 11 0 (by rw [Nat.pow_zero,Nat.mod_one,Nat.mod_one]; exact checked)
  have pos : 1 ≤ l := by
    by_contra! no
    rw [show l=0 by omega] at found
    simp [search,candidates] at found
  obtain ⟨j,_,fits⟩ := List.any_eq_true.mp found
  exact ⟨l,pos,le,_,show (2*j+v%2^l%2)%2 = _ by omega,fits⟩

private theorem masked {k s r S R : ℕ} (hs : s ≡ S [MOD 2^k]) (hr : r ≡ R [MOD 2^k])
    (test : ((S%2^k &&& (R%2^k)) != S%2^k) = true) : (s &&& r) ≠ s := by
  intro eq
  have lo : (s &&& r) % 2^k = s%2^k := congrArg (fun z => z%2^k) eq
  rw [Nat.and_mod_two_pow, (show s%2^k = S%2^k from hs), (show r%2^k = R%2^k from hr)] at lo
  exact (bne_iff_ne.mp test) lo

private theorem degree_two (z : ℕ) : (2*z)^2 / 2 = 2*z*z := by
  rw [show (2*z)^2=2*z*z*2 by ring,Nat.mul_div_cancel _ (by decide)]

theorem transport {b v d k D : ℕ} (lo : 1 ≤ k) (hi : k ≤ 11)
    (par : D%2 = (v%2^k)%2) (hd : d ≡ D [MOD 2^k])
    (f : fits k (b%2^k) (v%2^k) D = true) : Mixed.SafeDepth b v d := by
  have even : 2 ∣ 2^k := (show 2^1 ∣ 2^k from Nat.pow_dvd_pow 2 lo)
  refine ⟨(hd.of_dvd even).trans (show D ≡ v [MOD 2] from
    par.trans (Nat.mod_mod_of_dvd v even)),?_⟩
  intro t ht ht' i _hi status r choice s eq
  have times : t ∈ [8,4,2,6,1,3,5,7] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have ready := (List.all_eq_true.mp f) t times
  let M := 2^k
  let z := b+8*d
  let y := b%M+8*D
  let u := v%M
  let S := t*(D+1)+M-u
  let H := S+2*y*y+M-y%M
  have mpos : 0 < M := Nat.pow_pos (by decide)
  have nsub : M ∣ 2048 := Nat.pow_dvd_pow 2 hi
  have hz : z ≡ y [MOD M] :=
    (Nat.mod_modEq b M).symm.add (hd.mul_left 8)
  have e : i ≡ v [MOD 2048] := status
  have hkey : i ≡ u [MOD M] := (e.of_dvd nsub).trans (Nat.mod_modEq v M).symm
  have dist : t*(d+1) ≡ S+u [MOD M] := by
    have su : S+u=t*(D+1)+M :=
      Nat.sub_add_cancel (by have : u < M := Nat.mod_lt _ mpos;omega)
    rw [su]
    exact ((hd.add_right 1).mul_left t).trans (Nat.add_mod_right _ M).symm
  have checks :
      ((S%M &&& ((2*y)%M)) != S%M) = true ∧
      ((H%M &&& ((2*y*(2*y))%M)) != H%M) = true := by
    simp only [ok,Bool.and_eq_true] at ready
    exact ready
  rcases choice with rfl|rfl
  · apply masked (S:=S) _ (hz.mul_left 2) checks.1
    apply Nat.ModEq.add_right_cancel hkey
    rw [show s+i=t*(d+1) by omega]
    exact dist
  · have adjust : H+y ≡ S+2*y*y [MOD M] := by
      have sum : H+y%M = S+2*y*y+M :=
        Nat.sub_add_cancel (by have := Nat.mod_lt y mpos;omega)
      calc
        H + y ≡ H + y%M [MOD M] := (Nat.mod_modEq y M).symm.add_left H
        _ = S+2*y*y+M := sum
        _ ≡ S+2*y*y [MOD M] := by simp [Nat.ModEq]
    have drift : s ≡ H [MOD M] := by
      apply Nat.ModEq.add_right_cancel hkey
      apply Nat.ModEq.add_right_cancel hz
      change s+i+z = (2*z)^2 / 2 + t*(d+1) at eq
      rw [degree_two] at eq
      calc
        s+i+z = 2*z*z + t*(d+1) := eq
        _ ≡ 2*y*y + (S+u) [MOD M] := ((hz.mul_left 2).mul hz).add dist
        _ = S+2*y*y + u := by omega
        _ ≡ H+y+u [MOD M] := adjust.symm.add_right u
        _ = H+u+y := by omega
    rw [sq]
    exact masked drift ((hz.mul_left 2).mul (hz.mul_left 2)) checks.2

/-- In every interval of 2048 successive depths there is a safe one. -/
theorem window (b v start : ℕ) :
    ∃ d, start ≤ d ∧ d < start + 2048 ∧ Mixed.SafeDepth b v d := by
  obtain ⟨k,hk,le,D,par,valid⟩ := stage b v
  let M := 2^k
  have pos : 0 < M := Nat.pow_pos (by decide)
  have bound : M ≤ 2048 := Nat.pow_le_pow_right (by decide) le
  let gap := D%M + M - start%M
  have step : gap%M < M := Nat.mod_lt _ pos
  have same : start + gap%M ≡ D [MOD M] := by
    calc
      start + gap%M ≡ start%M+gap [MOD M] :=
        (Nat.mod_modEq start M).symm.add (Nat.mod_modEq gap M)
      _ = D%M + M := by unfold gap;have := Nat.mod_lt start pos;omega
      _ ≡ D [MOD M] := by simp [Nat.ModEq]
  exact ⟨start + gap%M, by omega, by omega, transport hk le par same valid⟩

end BarrierRoundTrip.Residue

#print axioms BarrierRoundTrip.Residue.stage
#print axioms BarrierRoundTrip.Residue.transport
#print axioms BarrierRoundTrip.Residue.window

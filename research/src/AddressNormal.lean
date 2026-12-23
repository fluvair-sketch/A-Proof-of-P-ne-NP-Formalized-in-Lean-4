import FreeEmit
import CoLevel

/-! A prefix-preserving, uniform Cook--Levin normal form for Σ₂ᴾ.
The generated CNF depends on x alone. An address of known even length
fixes precisely its first m variables before satisfiability is tested. -/
namespace BarrierRoundTrip.AddressNormal
open Complexity Complexity.SAT TapeCuts
open scoped Classical
noncomputable section

def room (p : Polynomial ℕ) (x : W) := 2 * p.eval x.length + 2

theorem room_fp (p : Polynomial ℕ) : UnaryFn (room p) := by
  have t := (UnaryFn.length (polyRulerFn_mem_FP p id_mem_FP)).of_eq
    (g:=fun z => p.eval z.length) (fun _ => polyRuler_length _ _)
  exact ((UnaryFn.const 2).mul t).add (UnaryFn.const 2)

def read (p : Polynomial ℕ) (x a : W) := (pairFst a).take (p.eval x.length)
def normalize (p : Polynomial ℕ) (w : W) :=
  pair (pairFst w) (read p (pairFst w) (pairSnd w))

theorem normalize_fp (p : Polynomial ℕ) : normalize p ∈ FP := by
  have len := (UnaryFn.length (polyRulerFn_mem_FP p pairFst_mem_FP)).of_eq
    (g:=fun z => p.eval (pairFst z).length) (fun _ => polyRuler_length _ _)
  exact mem_FP_pair pairFst_mem_FP
    (take_mem_FP (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP) len)

theorem exact_addresses (p : Polynomial ℕ) (S : Language) (x : W) :
    x ∈ polyExistsLang p S ↔
      ∃ a : W, a.length = room p x ∧ pair x a ∉ normalize p ⁻¹' Sᶜ := by
  simp only [Set.mem_preimage,Set.mem_compl_iff,not_not,normalize,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨b,le,ok⟩
    let extra := List.replicate (room p x - (2*b.length+2)) false
    refine ⟨pair b extra,?_,?_⟩
    · rw [pair_length,show extra.length = _ from List.length_replicate]
      unfold room;omega
    · rw [read,pairFst_pair,List.take_of_length_le le]
      exact ok
  · rintro ⟨a,_,ok⟩
    exact ⟨read p x a,List.length_take_le _ _,ok⟩

theorem machine {L : Language} (h : L ∈ NP) :
    ∃ (N : NTM 1) (q : Polynomial ℕ), N.DecidesInTime L (fun n => q.eval n) := by
  obtain ⟨d,hd⟩ := Set.mem_iUnion.mp h
  obtain ⟨k,M,t,dec,time⟩ := hd
  obtain ⟨N,T,c,sol,growth⟩ := M.exists_singleTape_decidesInTime dec time
  obtain ⟨q,bound⟩ := growth.pow_polynomial_bound
  exact ⟨N,q,sol.mono bound⟩

def program (N : NTM 1) (q : Polynomial ℕ) (x : W) (m : ℕ) :=
  free N (ticks q (pair x []) m) (pair x []) m

theorem program_fp (N : NTM 1) (q p : Polynomial ℕ) :
    (fun x => (program N q x (room p x)).encode) ∈ FP :=
  free_fp N q (mem_FP_pair id_mem_FP (constFn_mem_FP [])) (room_fp p)
    (by intro x;unfold room;omega)

theorem arithmetic {N : NTM 1} {q : Polynomial ℕ} {L : Language}
    (dec : N.DecidesInTime L (fun n => q.eval n)) (x a : W) :
    possible (program N q x a.length) a ↔ pair x a ∈ L := by
  rw [program,set_input]
  have join : pair x [] ++ a = pair x a := by simp [pair]
  rw [join,dec.2]
  simp [ticks]

def Normal (T : Language) (m : W → ℕ) (φ : W → CNF) :=
  UnaryFn m ∧ (fun x => (φ x).encode) ∈ FP ∧
  (∀ x, 0 < m x ∧ m x % 2 = 0 ∧ m x ≤ (φ x).encode.length) ∧
  ∀ x, x ∈ T ↔ ∃ a : W, a.length = m x ∧ ¬ possible (φ x) a

theorem construct (T : Language) (hT : T ∈ SigmaP 2) :
    ∃ m φ, Normal T m φ := by
  rw [show 2=1+1 by rfl,SigmaP_succ,CoLevel.pi_one] at hT
  obtain ⟨p,S,hs,rfl⟩ := hT
  have h : normalize p ⁻¹' Sᶜ ∈ NP := mem_NP_preimage (normalize_fp p) (mem_complClass.mp hs)
  obtain ⟨N,q,dec⟩ := machine h
  refine ⟨room p,fun x => program N q x (room p x),room_fp p,program_fp N q p,
    fun x => ⟨by unfold room;omega,by unfold room;omega,address_fits _ _ _ _⟩,fun x => ?_⟩
  rw [exact_addresses]
  refine exists_congr fun a => and_congr_right fun le => ?_
  rw [← arithmetic (q:=q) dec,le]

end
end BarrierRoundTrip.AddressNormal

#print axioms BarrierRoundTrip.AddressNormal.exact_addresses
#print axioms BarrierRoundTrip.AddressNormal.arithmetic
#print axioms BarrierRoundTrip.AddressNormal.construct

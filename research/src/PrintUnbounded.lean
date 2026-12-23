import PrintCollapse

/-! Polynomial-time printed covers and simple counting. The whole
binary tree is not covered. The unary spine is covered by one
candidate at each length. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section
open OracleControl (beyond)
open Tally (ones unary)

theorem unary_listed : listed unary := by
  refine ⟨_,UnaryFn.const 1,_,pairFst_mem_FP,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨0,Nat.zero_lt_one,by rw [pairFst_pair,ones,List.length_replicate];rfl⟩

theorem short {q} (u : UnaryFn q) (m : ℕ) : ∃ n>m, q (rule n)<2^n := by
  obtain ⟨_,_,_,_,p,t⟩ := u.mem_FP
  obtain ⟨d,_,bound⟩ := PNP.ClockBridge.shifted_clock t
  let M := BarrierRoundTrip.OracleWitness.machine []
  let j : Job := ⟨0,2^d,d,0,Fintype.card M.Q,
    BarrierRoundTrip.OracleCompile.encode M (Fintype.equivFin _)⟩
  obtain ⟨n,v,h⟩ := beyond j m
  have l := (p.output_length_le (rule n)).trans (bound _)
  rw [List.length_replicate,show (rule n).length=n from List.length_replicate] at l
  have c : (n+2)^d≤time j n := by
    change _ ≤ (2:ℕ)^d*(n+1)^d
    rw [←Nat.mul_pow];exact Nat.pow_le_pow_left (by omega) _
  exact ⟨n,v,(l.trans c).trans_lt h⟩

theorem full : ¬listed (Set.univ : Language) := by
  rintro ⟨q,u,f,_,h⟩
  obtain ⟨n,_,v⟩ := short u 0
  let y := fun i => f (pair (rule n) (rule i))
  let B := (Finset.univ : Finset (Fin n → Bool)).image List.ofFn
  have big : B.card=2^n := by
    unfold B
    rw [Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ]
    simp
  have t : B⊆(Finset.range (q (rule n))).image y := by
    intro w t
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨i,l,e⟩ := h (List.ofFn a) (Set.mem_univ _)
    rw [List.length_ofFn] at l e
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr l,e⟩
  have b := (Finset.card_le_card t).trans Finset.card_image_le
  rw [big,Finset.card_range] at b
  exact v.not_ge b

def folded (R : Language) : Language := (fun w : W => ones w.length) '' R

theorem tally (R : Language) : folded R⊆unary := by
  rintro _ ⟨w,_,rfl⟩;exact ⟨_,rfl⟩

theorem counts (R : Language) (n : ℕ) :
    containsLength (folded R) n ↔ containsLength R n := by
  constructor
  · rintro ⟨_,⟨w,p,rfl⟩,e⟩
    simp only [ones,List.length_replicate] at e;exact ⟨_,p,e⟩
  rintro ⟨w,t,rfl⟩
  exact ⟨_,⟨w,t,rfl⟩,List.length_replicate⟩

theorem enlarged {R : Language} (h : R.Infinite) : (folded R).Infinite := by
  apply (Sparse.infinite_iff _).mpr
  intro n
  obtain ⟨w,p,k⟩ := (Sparse.infinite_iff _).mp h n
  exact ⟨ones w.length,⟨_,p,rfl⟩,k.trans_eq List.length_replicate.symm⟩

theorem narrow (R : Language) : thin (folded R) := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
  simp only [ones,List.length_replicate] at h
  exact congrArg ones h

theorem identical (R : Language) : target R=target (folded R) :=
  Set.ext fun x => (counts R x.length).symm

end
end KnotRoundTrip.Next.Printability

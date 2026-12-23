import SensitivityInput

/-! Original unary code lengths, not a fixed-size abstraction
of a SAT variable or a pointer. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Overall.Expand (family guard start)
theorem one_size (j : ℕ) :
    (block j).encode.length=72*j+120 ∧
    (family (block j)).encode.length=72*j+444 := by
  simp only [block,clause,family,Overall.Expand.guard,Clause.mapVar,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,CNF.encode_cons,List.length_append,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.mapVar,Lit.pos,Lit.negVar,
    Overall.Expand.left,Overall.Expand.right,Lit.encodeRaw_length,CNF.encode_nil,
    List.length_cons,List.length_nil]
  constructor <;> ring

theorem sizes (n : ℕ) :
    (input n).encode.length=36*n^2+84*n ∧
    (family (input n)).encode.length=36*n^2+408*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have f : family (input n++block n)=family (input n)++family (block n) :=
      List.map_append
    rw [step,f,CNF.encode_append,CNF.encode_append,List.length_append,List.length_append,
      ih.1,ih.2,(one_size _).1,(one_size _).2]
    constructor <;> ring

theorem count (n : ℕ) : N n=36*n^2+84*n := by
  rw [N,page,Tandem.middle,Overall.hit,Overall.fixed_length,(sizes _).1]
theorem length (n : ℕ) : (page n).length=108*n^2+252*n+12 := by
  rw [page,Tandem.middle,Overall.word_size,Overall.exact_size,(sizes _).1];ring
theorem offset (e : 0<n) : origin n=36*n^2+408*n+1 := by
  rw [origin,start,(sizes _).2,max_eq_right (by nlinarith)]
theorem large (e : 0<n) : 2*n+6<origin n := by rw [offset e];nlinarith

open Fibre.Top (addr aux)
theorem aux_offset (n j : ℕ) : aux (page n) j = origin n+2*j+4+N n := by
  unfold aux addr Fibre.base
  rw [Sensitivity.task]
  rfl
theorem body (n : ℕ) : (page n).length≤372*n^2+12 := by
  rw [length];nlinarith [Nat.le_self_pow (by decide : 2≠0) n]

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity

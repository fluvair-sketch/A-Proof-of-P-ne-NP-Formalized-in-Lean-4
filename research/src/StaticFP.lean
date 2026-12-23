import StaticGate
import AddressNormal

/-! Uniform padding for a variable address length. No address or
witness is read by any of the maps constructed here. -/
namespace BarrierRoundTrip.Static
open Complexity Complexity.SAT TapeCuts
noncomputable section

theorem pad_bound (l m : ℕ) :
    2^(Nat.size (target l m)+1) ≤ 4*target l m := by
  have pos : 0 < Nat.size (target l m) := Nat.size_pos.mpr (by unfold target;omega)
  have prev : 2 ^ (Nat.size (target l m)-1) ≤ target l m := Nat.lt_size.mp (by omega)
  rw [show Nat.size (target l m)+1=Nat.size (target l m)-1+2 by omega,Nat.pow_add,
    show (2:ℕ)^2=4 by rfl]
  omega

theorem pad_fp {l m : W → ℕ} (hl : UnaryFn l) (hm : UnaryFn m) :
    UnaryFn (fun x => pad (l x) (m x)) := by
  have t : UnaryFn (fun x => target (l x) (m x)) :=
    ((hl.div (UnaryFn.const 2)).add (UnaryFn.const 26)).add ((UnaryFn.const 2).mul hm)
  exact ((UnaryFn.const 2).pow_of_le (t.size.add (UnaryFn.const 1))
    ((UnaryFn.const 4).mul t) (fun _ => pad_bound _ _)).sub t

theorem finish_fp {l m : W → ℕ} (hl : UnaryFn l) (hm : UnaryFn m) :
    (fun x => (finish (m x) (l x)).encode) ∈ FP := by
  have nilC : (fun _ : W => Clause.encode []) ∈ FP := constFn_mem_FP _
  have nilF : (fun _ : W => CNF.encode []) ∈ FP := constFn_mem_FP _
  have last := emit_lit true (pad_fp hl hm) nilC
  exact emit_clause (emit_lit true (UnaryFn.const 0)
    (emit_lit false (UnaryFn.const 0) last)) nilF

theorem formula_fp {φ : W → CNF} {m : W → ℕ}
    (hφ : (fun x => (φ x).encode) ∈ FP) (hm : UnaryFn m) :
    (fun x => (formula (φ x) (m x)).encode) ∈ FP := by
  have old : (fun x => (Pinned.exact3 (φ x)).encode) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp hφ Pinned.exact_fp) (fun x => Pinned.exact_correct (φ x))
  have endCode := finish_fp (UnaryFn.length old) hm
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP old endCode) fun x => ?_
  rw [formula,CNF.encode_append]

def pack (φ : CNF) (m : ℕ) : W := pair (formula φ m).encode (List.replicate m true)

theorem pack_fp {φ : W → CNF} {m : W → ℕ}
    (hφ : (fun x => (φ x).encode) ∈ FP) (hm : UnaryFn m) :
    (fun x => pack (φ x) (m x)) ∈ FP := mem_FP_pair (formula_fp hφ hm) hm.mem_FP

end
end BarrierRoundTrip.Static
#print axioms BarrierRoundTrip.Static.formula_fp
#print axioms BarrierRoundTrip.Static.pack_fp

import NLower

/-! An explicit observation of the actual printed formula. Bit four
of each expanded pair of clauses is the desired data bit. The offset
does not depend on the pointer's destination or any truth value. -/
namespace KnotRoundTrip.Next.Fan
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n : ℕ}

def shiftPair (a b c : Lit) (k : ℕ) : CNF :=
  [[Guard.pin,rise a,Lit.pos k],[Lit.negVar k,rise b,rise c]]

def chunk (r : Rule n) (j : Fin n) (k : ℕ) :=
  shiftPair ⟨r.value j,j.val⟩ ⟨r.value j,j.val⟩ (Lit.negVar (r.atBit j).val) k ++
  shiftPair (Lit.pos (n-(r.atBit j).val)) (Lit.pos 0) (Lit.negVar 0) (k+1)

theorem chunk_len (r : Rule n) (j : Fin n) (k : ℕ) :
    (CNF.encode (chunk r j k)).length=72+2*n+4*j.val+8*k := by
  have h := (r.atBit j).isLt
  simp only [chunk,CNF.encode_append,List.length_append,shiftPair,CNF.length_encode,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Guard.pin,rise,Lit.mapVar,Lit.pos,
    Lit.negVar,Lit.encodeRaw_length]
  omega

theorem emit (r : Rule n) (j : Fin n) (k : ℕ) (φ : CNF) :
    (part k (main r j::extra r j::φ)).encode=
      (CNF.encode (chunk r j k))++(part (k+2) φ).encode := by
  rw [main,extra,part_cons,part_cons,← CNF.encode_append]
  rfl

theorem local_bit (r : Rule n) (j : Fin n) (k : ℕ) (φ : CNF) :
    Assignment.get (part k (main r j::extra r j::φ)).encode 4=r.value j := by
  rw [main,part_cons]
  rfl

def offset (n base k j : ℕ) := j*(62+2*n+4*base+8*k)+10*j^2+4
theorem next (n base k j : ℕ) :
    offset n base k (j+1)=72+2*n+4*base+8*k+offset n (base+1) (k+2) j := by
  unfold offset;ring

theorem fixed_scan (r : Rule n) (k base m : ℕ) (f : Fin m → Fin n)
    (l : ∀ j, (f j).val=base+j.val) (j : Fin m) :
    Assignment.get
      (part k ((List.ofFn (fun i => [main r (f i),extra r (f i)])).flatten ++ repeatEnd n)).encode
      (offset n base k j.val)=r.value (f j) := by
  induction m generalizing k base with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    simp only [List.cons_append,List.nil_append]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,show offset n base k 0=4 by simp [offset]]
      exact local_bit _ _ _ _
    | succ j =>
      have len : (CNF.encode (chunk r (f 0) k)).length=72+2*n+4*base+8*k := by
        rw [chunk_len,l];simp
      rw [Fin.val_succ,next,emit,← len,Assignment.get,List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
      exact ih (k+2) (base+1) (fun i => f i.succ) (fun i => by
        rw [l,Fin.val_succ];omega) j

theorem formula_scan (r : Rule n) (j : Fin n) :
    Assignment.get (panel r) (offset n 0 (beginAt n) j.val)=r.value j := by
  rw [fixed]
  exact fixed_scan r _ 0 n id (fun i => (Nat.zero_add _).symm) j

end
end KnotRoundTrip.Next.Fan

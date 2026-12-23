import VLFibreOrder

/-! The equality cases have exactly one form per variable, with
only the position of the distinguished literal left free. -/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Count (cost cost_eq)
variable {m : ℕ} {i : Fin (m+1)} {c : Clause}

def key (v : ℕ) : Lit := ⟨alt v,v⟩
def pad (v : ℕ) : Lit := ⟨decide (v ≠ 0),0⟩
def piece (v : ℕ) : Fin 3 → Clause
  | 0 => [key v,pad v,pad v]
  | 1 => [pad v,key v,pad v]
  | 2 => [pad v,pad v,key v]

theorem zero_piece (j : Fin 3) : piece 0 j = piece 0 0 := by
  fin_cases j <;> rfl

theorem piece_len (v : ℕ) (j : Fin 3) : (piece v j).length = 3 := by
  fin_cases j <;> rfl

theorem piece_cost (v : ℕ) (j : Fin 3) : cost (piece v j) = 14 + 2*v := by
  fin_cases j <;> simp [piece,cost_eq,key,pad]

theorem index_eq {u v : ℕ} {j k : Fin 3} (e : piece u j = piece v k) : u = v := by
  have h := congrArg cost e
  rw [piece_cost,piece_cost] at h
  omega

theorem place_eq {v : ℕ} (pos : 0 < v) {j k : Fin 3} (e : piece v j = piece v k) :
    j = k := by
  have ne : key v ≠ pad v := fun h =>
    (Nat.ne_of_gt pos) (congrArg Lit.var h)
  fin_cases j <;> fin_cases k <;> simp_all [piece,Ne.symm ne]

theorem sign_of_flip (h : Critical i c) {l : Lit} (mem : l ∈ c) :
    l.sign = !(Assignment.get (flip i) l.var) := by
  have ne : Assignment.get (flip i) l.var ≠ l.sign := by
    intro eq
    exact h.2.2 (List.any_eq_true.mpr ⟨_,mem,by simp [Lit.eval,eq]⟩)
  cases a : Assignment.get (flip i) l.var <;> cases b : l.sign <;> simp_all

theorem forced_key (h : Critical i c) {l : Lit} (mem : l ∈ c) (v : l.var=i.val) :
    l = key i.val := by
  have s := sign_of_flip h mem
  rw [v,flip_bit,Bool.not_not] at s
  exact Lit.mk.injEq _ _ _ _ |>.mpr ⟨s,v⟩

theorem forced_pad (h : Critical i c) {l : Lit} (mem : l ∈ c) (v : l.var=0) :
    l = pad i.val := by
  have s := sign_of_flip h mem
  rw [v] at s
  have sign : l.sign = decide (i.val ≠ 0) := by
    by_cases e : i.val=0
    · have t := flip_bit i
      rw [e] at t
      rw [s,t,e]
      rfl
    · have t := unchanged i 0 (Ne.symm e)
      have a : Assignment.get (seed m) 0 = false := seed_bit (0:Fin (m+1))
      rw [s,t,a,decide_eq_true e]
      rfl
  exact Lit.mk.injEq _ _ _ _ |>.mpr ⟨sign,v⟩

theorem classify (h : Critical i c) (tight : cost c = 14+2*i.val) :
    ∃ j, c = piece i.val j := by
  have len := h.1
  obtain ⟨l,mem,v⟩ := distinguished h
  rcases c with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at len
  rw [cost_eq] at tight
  have A : a ∈ [a,b,c] := by simp
  have B : b ∈ [a,b,c] := by simp
  have C : c ∈ [a,b,c] := by simp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨0,by simp only [piece,forced_key h A v,forced_pad h B (by omega),
        forced_pad h C (by omega)]⟩
  · exact ⟨1,by simp only [piece,forced_pad h A (by omega),forced_key h B v,
        forced_pad h C (by omega)]⟩
  · exact ⟨2,by simp only [piece,forced_pad h A (by omega),forced_pad h B (by omega),
        forced_key h C v]⟩

theorem evaluate (v : ℕ) (j : Fin 3) (w : Word) (z : Assignment.get w 0 = false) :
    Clause.eval w (piece v j) = true ↔ Assignment.get w v = alt v := by
  by_cases e : v=0
  · subst v
    rw [zero_piece]
    simp [piece,key,pad,Lit.eval,Clause.eval,z,alt]
  · fin_cases j <;> simp [piece,key,pad,e,Clause.eval,Lit.eval,z]

theorem forced_zero (j : Fin 3) (w : Word) :
    Clause.eval w (piece 0 j) = true ↔ Assignment.get w 0 = false := by
  rw [zero_piece]
  simp [piece,key,pad,Lit.eval,Clause.eval,alt]

end
end VerifierLift.Fibre

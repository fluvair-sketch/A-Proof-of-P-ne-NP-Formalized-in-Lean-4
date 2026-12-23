import CubeHeadNames

/-! A second short code adds the one missing Boolean fact, and no other
fact. Its gate count is linear in the field width. The length estimate
is for the serialized unary encoding used by the actual worker. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant
open Coast.Native
open scoped Classical
noncomputable section
variable {P : Packet} {C G : RawCircuit} {z : W} {n : ℕ}

def token (P : Packet) :=
  query P.D P.w 0 (viewMeta P.cfg) (startPair P) (Staged.initial P (startPair P))

def augmented (P : Packet) (C G : RawCircuit) :=
  ∀ s : W, s.length=width P.w →
    (Binary.observe G s=true ↔ Binary.observe C s=true ∨ s=token P)

theorem restore (P : Packet) (wf : C.WellFormed (width P.w)) :
    ∃ G, G.WellFormed (width P.w) ∧ G.length≤C.length+6*width P.w+4 ∧ augmented P C G := by
  let w := width P.w
  let F := Early.Words.exactWord 0 (token P)
  have len : (token P).length=w := fixed .. 
  have shape : Groups.legal w F := by
    intro i h
    have bound := Early.Words.exact_shape (show i ∈ (Early.Words.exactWord 0 (token P)).vars from h)
    rwa [Nat.zero_add,len] at bound
  obtain ⟨ok,sz,read⟩ := Raw.render w F (by unfold w width;omega) shape
  obtain ⟨G,valid,fee,use⟩ := Raw.disjunction wf ok
  refine ⟨G,valid,?_,fun s size => ?_⟩
  · have cost : F.size≤6*w+3 := by
      have t := Early.Words.exact_cost 0 (token P)
      rw [len] at t;exact t
    rw [sz] at fee
    unfold w at cost
    omega
  rw [use s size,Bool.or_eq_true,read s size]
  exact or_congr Iff.rfl (Early.Words.field [] s [] (x:=s) (want:=token P)
    (j:=0) (by simp) rfl (size.trans len.symm))

theorem price (len : P.w=2*n+3) (big : 131072≤n)
    (wf : G.WellFormed (width P.w)) (low : G.length≤100*(P.w+1)) : G.encode.length≤n^3 := by
  have gate : G.length≤201*n := by omega
  have wires : width P.w≤15*n := by unfold width;omega
  have l := RawCircuit.encode_length_le _ _ G rfl wf.2
  have k := Nat.mul_le_mul gate
    (show 2*(width P.w+G.length)+5≤433*n by omega)
  have a : n≤n^2 := Nat.le_self_pow (by decide) n
  have b : 131072*n^2 ≤ n^3 := by
    rw [pow_succ n 2,Nat.mul_comm (n^2)]
    exact Nat.mul_le_mul_right _ big
  rw [show 201*n*(433*n)=87033*n^2 by ring] at k
  omega

theorem code_pair (P : Packet) (fit : P.D.w<P.w)
    (len : P.w=2*n+3) (big : 131072≤n) :
    ∃ C G : RawCircuit, C.WellFormed (width P.w) ∧ C.encode.length≤n^3 ∧
      G.WellFormed (width P.w) ∧ G.encode.length≤n^3 ∧ held P C ∧ augmented P C G := by
  obtain ⟨C,wf,l,h⟩ := build P fit
  obtain ⟨G,valid,fee,u⟩ := restore P wf
  have c : G.length≤100*(P.w+1) := by unfold width at fee;omega
  exact ⟨C,G,wf,small len big wf l,valid,price len big valid c,h,u⟩

theorem augmented_read (a : augmented P C G) (t : ℕ) (m : Meta P.D.toTM.Q)
    (loc : Addr) (ink : Ink) :
    inv P G t m loc ink=true ↔
      inv P C t m loc ink=true ∨ query P.D P.w t m loc ink=token P :=
  a _ (fixed ..)

end
end KnotRoundTrip.Next.Saturation.Head

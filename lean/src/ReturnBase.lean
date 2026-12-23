import ReturnMask

/-! A uniform reverse compiler with the actual size certificate of
Static.formula. The bit masks below are taken on the native records.
No new padding is applied to the output of the reverse compiler. -/
namespace Elevator.ReturnSample
open Complexity LivePairs FixedTests SecondExchange BarrierRoundTrip
open Shores (span_fp)
open Stars (vertex)
open scoped Classical
noncomputable section

def StaticCompiler (G : W → W) :=
  Reverse.Compiler G ∧ ∀ x, ∃ φ, G x=Static.pack φ (Shores.span x)

theorem build : ∃ G, StaticCompiler G := by
  obtain ⟨N,q,run⟩ := AddressNormal.machine Reverse.family_np
  let φ := fun x => AddressNormal.program N q x (Shores.span x)
  let G := fun x => Static.pack (φ x) (Shores.span x)
  have even (x : W) : Shores.span x % 2=0 := by unfold Shores.span;omega
  have fp : (fun x => (φ x).encode) ∈ FP :=
    TapeCuts.free_fp N q (mem_FP_pair id_mem_FP (constFn_mem_FP [])) span_fp
      (by intro x;unfold Shores.span;omega)
  have size (x : W) : Shores.span x ≤ (φ x).encode.length := TapeCuts.address_fits _ _ _ _
  refine ⟨G,⟨Static.pack_fp fp span_fp,?_,fun x => Stars.fixed_length (φ x) _ ,?_⟩,
    fun x => ⟨φ x,rfl⟩⟩
  · intro x a v
    have len := (Stars.fixed_length (φ x) (Shores.span x) a).mp v
    have all := Cut.read_cut (φ x) _ (size x) (even x) a len odd_k15 odd_k15
    unfold G
    rw [Static.base_pack]
    exact ⟨(Static.valid_iff _ _ (size x) (even x) a).mpr len,
      ((Static.full _ _ (size x) (even x)).1 a len).2.2.1,
      Cut.address (φ x) _ (size x) a len,all.2.2.2.2.2.1⟩
  · intro x a v
    have len := (Stars.fixed_length (φ x) (Shores.span x) a).mp v
    have h := AddressNormal.arithmetic (q:=q) run x a
    rw [len] at h
    exact (Stars.support _ _ (size x) a len).trans h

theorem residue {r z d c t : ℕ} (eq : r+c*t=z+d) (mult : t∣z) (small : d<t) :
    r%t=d := by
  obtain ⟨a,rfl⟩ := mult
  rw [← Nat.add_mul_mod_self_right r c t,eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]

theorem radii {G : W → W} (g : StaticCompiler G) (n : ℕ) :
    let y := G (form n).encode
    baseOK n (2*(pairFst y).length+12+(1008*B n-14)) ∧
    baseOK n (2*y.length+12+(1008*B n-14)) := by
  obtain ⟨φ,e⟩ := g.2 (form n).encode
  dsimp only
  rw [e,Static.pack,pairFst_pair,pair_length,List.length_replicate]
  let m := Shores.span (form n).encode
  let L := (Static.formula φ m).encode.length
  obtain ⟨k,pow⟩ : ∃ k : ℕ, L+38+4*m=2^k := ⟨_,Static.power φ m⟩
  have len : m=1008*B n-14 := span n
  have l := lower n
  have le : n+16≤k := by
    by_contra! lt
    have bad := Nat.pow_lt_pow_right (by decide : 1<2) lt
    rw [← period] at bad
    omega
  have dv : 4*B n∣2^k := by rw [period];exact Nat.pow_dvd_pow 2 le
  change baseOK n (2*L+12+(1008*B n-14)) ∧ baseOK n (2*(2*L+2+m)+12+(1008*B n-14))
  constructor
  · left
    exact residue (c:=1764) (z:=2*2^k) (by omega) (dvd_mul_of_dvd_right dv _) (by omega)
  · right
    exact residue (c:=3276) (z:=4*2^k) (by omega) (dvd_mul_of_dvd_right dv _) (by omega)

end
end Elevator.ReturnSample
#print axioms Elevator.ReturnSample.build
#print axioms Elevator.ReturnSample.radii

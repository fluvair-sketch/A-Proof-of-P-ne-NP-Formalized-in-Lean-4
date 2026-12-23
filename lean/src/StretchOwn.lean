import StretchPhysical
import ExitWriter

/-! One fixed machine, arbitrarily many literal padded instances.
The oracle-free expansion is performed by this machine, while
the row language still receives ordinary, short native packets. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety
variable {D : TM k} {pad : ℕ}
def good (K : ℕ) (D : TM k) (pad : ℕ) :=
  PacketRunAt (target K) (fun m => (m+1)^2) (nativePackedCompilerTM D) pad
def changed (K : ℕ) (D : TM k) (pad : ℕ) :=
  atSize (extent K (page D pad).length)

set_option maxHeartbeats 400000 in
theorem physical (h : light D (target K)) :
    ∃ l, ∀ pad≥l, good K D pad := by
  obtain ⟨T,d,b,r⟩ := h
  let M := nativePackedCompilerTM D
  let desc := encodeDesc M.descOfTM
  obtain ⟨l,a⟩ := fits desc.length k b
  refine ⟨l,fun pad v => ?_⟩
  let L := (selfPadded M pad).length
  let n := (page D pad).length
  have e : n=2*desc.length+2+L.bits.length := pair_length desc L.bits
  have s : l≤L := by
    unfold L selfPadded
    rw [List.length_append,List.length_replicate]
    exact v.trans (Nat.le_add_left _ _)
  have bnd := (a L s 0 (Nat.zero_le _)).1
  obtain ⟨c,t,u,p,g,y,no⟩ := d (page D pad)
  have f : t≤allowance (2*desc.length+2+L.bits.length) := by
    rw [←e];exact u.trans (r n (by rw [e];exact bnd))
  have cap : nativePackedPrepCost desc.length L L.bits.length + 1 +
      nativePackedTailCost L.bits.length n k t ≤ (L+1)^2 := by
    rw [e]; exact (a L s t f).2
  obtain ⟨j,q,z,m,w,hb,_⟩ := nativePackedCompiler_run D M.descOfTM (List.replicate pad false) p g
  refine ⟨j,z,q.trans cap,m,w,fun l => hb.mpr (y l),fun l => ?_⟩
  by_contra s
  exact Γ.noConfusion ((hb.mp l).symm.trans (no s))

theorem absence (h : good K D pad) : page D pad∉changed K D pad := by
  have b : PacketRunAt (changed K D pad) (fun m => (m+1)^2)
      (nativePackedCompilerTM D) pad := by
    obtain ⟨t,c,v,w,q,e⟩ := h
    exact ⟨t,c,v,w,q,(packet _ _).symm.trans e⟩
  exact actualCompact_no_own_acceptance_of_quadratic D 2 pad _ (by decide) b

theorem original_run (h : good K D pad) : real D pad := by
  have no : page D pad∉target K := mt (packet _ _).mp (absence h)
  obtain ⟨t,c,v,w,q,e⟩ := h
  exact ⟨t,c,v,w,q,iff_of_false (fun g => no (original_sub K g)) (mt e.mpr no)⟩

theorem unpaid (h : good K D pad) :
    let P := Verdict.pack D pad
    let V := extent K (page D pad).length
    ¬∃ C : CircuitCode.RawCircuit, C.encode.length≤V^3 ∧
      ∀ r∈CoastlineQ.Quant.rows P,
        Coast.Native.clears P.D P.w P.d P.cfg P.state C r := by
  dsimp only
  rintro ⟨C,m,u⟩
  apply absence h
  refine (exact _ _).mpr ⟨uniformCompactDomain_own _ _,C.encode,m,fun r len =>
    (applies _ _ _).mpr ⟨uniformCompactDomain_own _ _,?_⟩⟩
  exact (worker _ _ _ _).trans (congrArg (fun b => [b]) (u r (len.trans (packet_length D pad))))

theorem grows (D : TM k) (N : ℕ) : ∀ pad≥2^N, N≤(page D pad).length := by
  intro pad u
  have v : N<(selfPadded (nativePackedCompilerTM D) pad).length.size := by
    rw [selfPadded,List.length_append,List.length_replicate]
    exact Nat.lt_size.mpr (u.trans (Nat.le_add_left _ _))
  rw [page,selfPacket,pair_length,Nat.size_eq_bits_len];omega

end
end KnotRoundTrip.Next.Shore.Stretch

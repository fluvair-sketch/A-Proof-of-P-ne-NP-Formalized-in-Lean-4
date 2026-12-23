import OwnSliceBilling

/-! One failing row, with the entire original verifier and the
original budget. Removing that row alone leaves an explicit code.
Every correct response to that code is forced byte for byte. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

def fields {Q : Type} (z y : Cfg 1 Q) : NativeJoin.Old :=
  fun i => viewCell z (extendAddr (viewMeta z) (heads (viewMeta y)) i)

def At (P : Packet) (t : ℕ) (z y : Cfg 1 P.D.toTM.Q) (r : Bits) :=
  decodeTrialBits (k:=2) P.w P.state r =
    some (.closure t (viewMeta z) (heads (viewMeta y)) (fields z y))

variable {j t R : ℕ} (A : TM j) (x : Qualified A) {r s : Bits} {G : RawCircuit}
  {z y : Cfg 1 (machine A).toTM.Q}

def Only (r : Bits) (G : RawCircuit) :=
  original A x G ∧ r.length=Shore.width ((family A).packet x) ∧
    ∀ s : Bits, Shore.rawTest ((family A).packet x) G.encode s≠[true] ↔ s=r

def Critical (t : ℕ) (r : Bits) :=
  ∃ (z y : Cfg 1 (machine A).toTM.Q) (G : RawCircuit),
    (machine A).toTM.reachesIn t (packet A x).cfg z ∧ (machine A).toTM.step z=some y ∧
    At (packet A x) t z y r ∧ Only A x r G

theorem decoded (critical : Critical A x t r) : Decoded (packet A x) t r := by
  obtain ⟨z,y,_,_,_,exactRow,_⟩ := critical
  exact ⟨viewMeta z,heads (viewMeta y),fields z y,exactRow⟩

theorem same_row (a : At (packet A x) t z y r) (b : At (packet A x) t z y s) : r=s :=
  Code.inject (state:=(packet A x).state) (Code.native (D:=machine A)) a b

theorem failure (G : RawCircuit) (low : original A x G) :
    ∃ r : Bits, r.length=Shore.width ((family A).packet x) ∧
      Shore.rawTest ((family A).packet x) G.encode r≠[true] := by
  by_contra! all
  have valid := NativeSafety.uniformCompactDomain_own A x.val
  apply Own.no A x
  exact ⟨valid,G.encode,low.2,fun r h => (Shore.applies _ _ _).mpr ⟨valid,all r h⟩⟩

theorem point (path : (machine A).toTM.reachesIn t (packet A x).cfg z)
    (move : (machine A).toTM.step z=some y) (low : original A x G)
    (narrow : ∀ s, ¬clears (packet A x).D (packet A x).w (packet A x).d
      (packet A x).cfg (packet A x).state G s → At (packet A x) t z y s) :
    ∃ r, Critical A x t r := by
  obtain ⟨r,size,bad⟩ := failure A x G low
  have q := narrow r (mt (worker A x G r).mpr bad)
  refine ⟨r,z,y,G,path,move,q,low,size,fun s => ⟨?_,?_⟩⟩
  · intro fail
    exact same_row A x (narrow s (mt (worker A x G s).mpr fail)) q
  · rintro rfl
    exact bad

theorem without_row {S : Finset Bits} (only : Only A x r G) (notIn : r∉S) :
    Shore.fits ((family A).packet x) S := by
  refine ⟨G.encode,only.1.2,fun s mem => ?_⟩
  exact Classical.byContradiction fun no => notIn (((only.2.2 s).mp no) ▸ mem)

theorem compulsory {S : Finset Bits} (critical : Critical A x t r)
    (block : ¬Shore.fits ((family A).packet x) S) : r∈S := by
  obtain ⟨_,_,_,_,_,_,p⟩ := critical
  exact Classical.byContradiction fun missing => block (without_row A x p missing)

theorem forced {F : Bits → Bits} (honest : reply ((family A).packet x) F)
    (only : Only A x r G) : F G.encode=r :=
  (only.2.2 _).mp (honest G.encode only.1.2).2

theorem original_witness {F : Bits → Bits} (only : Only A x r G)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (miss : F (pair ((family A).packet x) G.encode)≠r) :
    Coast.Eligible Shore.dom Shore.body Shore.width ((family A).packet x) G.encode := by
  let p := (family A).packet x
  have valid : p∈Shore.dom := NativeSafety.uniformCompactDomain_own A x.val
  refine ⟨valid,only.1.2,?_⟩
  by_contra fail
  obtain ⟨_,b⟩ := (audit p valid G.encode).mp fail
  exact miss ((only.2.2 _).mp (fun ok => b ((Shore.applies _ _ _).mpr ⟨valid,ok⟩)))

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.point
#print axioms CoastlineQ.Own.Slice.without_row
#print axioms CoastlineQ.Own.Slice.compulsory
#print axioms CoastlineQ.Own.Slice.original_witness

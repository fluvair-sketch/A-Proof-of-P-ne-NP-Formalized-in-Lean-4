import CutEnds

/-! A release at time H supplies a paid candidate whose only
possible failures are genuine late FORBID tests. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack rule)
variable {D : TM k} {pad : ℕ} {S : Finset Bits}

theorem open_gate (w : Windows P n H) :
    ∃ C, within P.w n C ∧ ∀ r,
      ¬clears P.D P.w P.d P.cfg P.state C r → finish P H r := by
  obtain ⟨a,b,l,m,c⟩ := info w
  obtain ⟨X,r,f,e⟩ := across w.base b a l
  let clock := Words.cmp false 0 (Nat.toBits P.w H)
  let G := BoolFormula.disj (.neg clock) X
  have valid : ∀ i∈G.vars, i<Coast.Native.width P.w := by
    intro i p
    simp only [G,BoolFormula.vars,Finset.mem_union] at p
    rcases p with u|u
    · have v := Words.shape u
      rw [Nat.length_toBits] at v;unfold Coast.Native.width;omega
    exact r _ u
  have k : clock.size≤3*P.w+1 := by
    simpa only [Nat.length_toBits] using Words.cost false 0 (Nat.toBits P.w H)
  have size : G.size≤bound P (window n H) := by
    unfold bound;rw [show G.size=(clock.size+1)+X.size+1 from rfl];omega
  let W := Coast.Native.width P.w
  let C := G.compileRaw W
  obtain ⟨wf,j,z⟩ := Raw.render W G (by unfold W Coast.Native.width;omega) valid
  have fee : C.encode.length≤Coast.Table.price W C.length :=
    RawCircuit.encode_length_le _ _ _ rfl wf.2
  let A := invariantOfCode (k:=2) P.D P.w C
  have hs : H<2^P.w := by omega
  have t (j : ℕ) (q : Meta P.D.toTM.Q) (a : Addr) (v : Ink) (y : j<2^P.w) :
      A j q a v=true ↔ (j≤H → X.eval (Coast.Table.atBit (query P.D P.w j q a v))=true) := by
    let x := query P.D P.w j q a v
    have g : x.length=W := fixed q a v
    change Binary.observe (G.compileRaw W) x=true ↔ _
    rw [z x g]
    simp only [G,BoolFormula.eval,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
      x,clock,timed _ _ _ _ y hs,imp_iff_not_or]
  have read : Free P H A := by
    constructor
    · intro j q a v x
      rw [t _ _ _ _ x.1,e j q a v x,exactRead]
      exact ⟨fun h l => (h l).2,fun h l => ⟨l,h l⟩⟩
    exact fun j q a v lt s => (t _ _ _ _ s).mpr (fun k => (not_le.mpr lt k).elim)
  have cap : n+1+H<2^P.w := by omega
  exact ⟨C,⟨wf,fee.trans ((Coast.Table.mono (j.trans_le size)).trans c)⟩,
    fun _ q => terminal w.base cap w.neg read q⟩

theorem endpoints (w : Windows (pack D pad) (page D pad).length H)
    (s : ¬Shore.fits (page D pad) S) :
    (∃ i∈S, start (pack D pad) i) ∧ ∃ y∈S, finish (pack D pad) H y := by
  obtain ⟨C,c,v⟩ := open_gate w
  obtain ⟨y,t,f⟩ := find_no s c
  refine ⟨?_,y,t,v y f⟩
  by_contra! z
  have n := Cone.minimum (show page D pad∈dom from uniformCompactDomain_own _ _)
  refine s ⟨Cone.black.encode,(show Cone.black.encode.length≤2^3 by decide).trans
    (Nat.pow_le_pow_left n 3),fun i l => ?_⟩
  apply (worker D pad Cone.black i).mpr
  by_contra x
  exact z i l (beginning _ x)

end
end KnotRoundTrip.Next.Shore.Cut

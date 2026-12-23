import ClipRows

/-! An upper bound using the original serialized circuit. Halt and
output, as well as the time window, are all proved independently. -/
namespace KnotRoundTrip.Next.Shore.Clip
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (Old Loc prior prior_at)
open scoped Classical
noncomputable section
variable {P : Packet} {H t j n : ℕ} {U : Finset Writable}
  {ctrl : ℕ → Meta P.D.toTM.Q} {ink : ℕ → Writable → Γ}
  {A : BoolInv 2 P.D.toTM.Q} {m : Meta P.D.toTM.Q} {a : Addr}
  {v : Old} {r : Bits}

theorem front (D : TMDesc) {H w : ℕ} (e : H<2^w) :
    Tests D w (3*w+1) (fun t _ _ _ => t≤H) := by
  refine ⟨Words.cmp false 0 (Nat.toBits w H),?_,?_,?_⟩
  · intro i u
    have s := Words.shape u
    rw [Nat.length_toBits] at s;unfold Coast.Native.width;omega
  · simpa only [Nat.length_toBits] using Words.cost false 0 (Nat.toBits w H)
  intro t m a v p
  have aux (x : Bits) :
      (Words.cmp false 0 (Nat.toBits w H)).eval (Coast.Table.atBit (Nat.toBits w t++x))=true ↔ t≤H := by
    simpa only [List.length_nil,List.nil_append,Nat.fromBits_toBits e,
      Nat.fromBits_toBits p.1,Bool.false_eq_true,ite_false] using
      Words.eval false [] (Nat.toBits w t) (Nat.toBits w H) x (by simp [Nat.length_toBits])
  simp only [format,typedInvHeader,List.append_assoc]
  exact aux _

def solves (P : Packet) (C : RawCircuit) :=
  C.WellFormed (Coast.Native.width P.w) ∧ ∀ r,
    clears P.D P.w P.d P.cfg P.state C r

def bill (w H : ℕ) := 516*(H+1)*(w+1)

theorem upper (neg : Negative P.D P.w P.d P.cfg) {f : Cfg 1 P.D.toTM.Q}
    (p : P.D.toTM.reachesIn H P.cfg f) (stop : P.D.toTM.halted f) (cap : H≤P.d) :
    ∃ C, solves P C ∧ C.length≤bill P.w H ∧
      C.encode.length≤Coast.Table.price (Coast.Native.width P.w) (bill P.w H) := by
  obtain ⟨ctrl,ink,U,E,b,q,ini,seq,out,heads,move,last⟩ := Early.trace P neg H cap
  obtain ⟨_,_,w⟩ := neg.space
  have h : Segment P H U ctrl ink := ⟨b,by omega,ini,seq,out,heads,move,last⟩
  have a : Tests P.D P.w (512*(H+1)*(P.w+1)) (Matches H U ctrl ink) :=
    Early.render neg.stateFits b q
  obtain ⟨G,fits,size,correct⟩ := (front P.D b.fits).both a
  let W := Coast.Native.width P.w
  let C := G.compileRaw W
  obtain ⟨wf,l,g⟩ := Raw.render _ G (by unfold W Coast.Native.width;omega : 0<W) fits
  have len : C.length≤bill P.w H := by
    refine l.trans_le (size.trans ?_)
    unfold bill;nlinarith
  have cost : C.encode.length≤Coast.Table.price W C.length :=
    RawCircuit.encode_length_le _ _ _ rfl wf.2
  refine ⟨C,⟨wf,fun r => ?_⟩,len,cost.trans (Coast.Table.mono len)⟩
  have u : Closed P H U ctrl ink (invariantOfCode (k:=2) P.D P.w C) := by
    intro t m a v fit
    let x := query P.D P.w t m a v
    have length : x.length=W := fixed m a v
    change Binary.observe C x=true ↔ _
    rw [g x length]
    exact correct _ _ _ _ fit
  exact accepted h (halted h p stop) u r

end
end KnotRoundTrip.Next.Shore.Clip

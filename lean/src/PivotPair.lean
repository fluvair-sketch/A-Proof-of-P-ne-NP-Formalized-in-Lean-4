import PivotAnchor

/-! A pair of different KEEP rows with identical semantic effect
once their two FORBID rows have been checked. The rows and the
two anchors are chosen before the contender. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Tickets (two)
open CoastlineQ.NativeJoin (prior_at heads_available Old heads letters)
open Verdict (pack rule)
open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactDomain_own fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k pad j t H : ℕ} {D : TM k} {P : Packet} {r y c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
variable {F : Verdict.Rule P.D.toTM} {b : Bool}
open CoastlineQ.NativeJoin (Loc)

structure Twin (P : Packet) (F : Verdict.Rule P.D.toTM) (H : ℕ) (r : Bits)
    (t : ℕ) (m : Meta P.D.toTM.Q) (v : Old) (b : Bool) (z y : Bits) : Prop where
  length : z∈CoastlineQ.Quant.rows P
  front : z.take (2+5*P.w)=r.take (2+5*P.w)
  data : Triple P F H z t m (targets m b) (olds v b)
  check : anchor P t m (targets m b) (olds v b) y

theorem double (h : Stop.Codec P) (w : Triple P F H r t m a v) :
    ∃ z y : Bool → Bits, Function.Injective z ∧ Function.Injective y ∧
      ∀ b, Twin P F H r t m v b (z b) (y b) := by
  have f (b : Bool) : ∃ z y, Twin P F H r t m v b z y := by
    obtain ⟨z,l,q,d⟩ := echo w b
    obtain ⟨y,k⟩ := pin d h
    exact ⟨z,y,l,q,d,k⟩
  choose z y family using f
  have x : z false≠z true := by
    intro e
    have d := (family false).data.decoded
    rw [e,(family true).data.decoded] at d
    have neq := diff m
    simp only [Option.some.injEq,Trial.closure.injEq] at d
    exact neq d.2.2.1.symm
  have j : y false≠y true := by
    intro e
    have d := (family false).check.2
    rw [e,(family true).check.2] at d
    have neq := diff m
    simp only [Option.some.injEq,Trial.forbid.injEq] at d
    exact neq d.2.2.1.symm
  refine ⟨z,y,?_,?_,family⟩
  · intro i k u
    cases i <;> cases k <;> first | rfl | exact (x u).elim | exact (x u.symm).elim
  intro i k u
  cases i <;> cases k <;> first | rfl | exact (j u).elim | exact (j u.symm).elim

theorem said (a : values P t m a v C) : dual P t m v C := by
  unfold dual
  rw [a.2.1,a.2.2.1]
  exact ⟨rfl,rfl⟩

variable {U : Finset Bits} {m : Meta (pack D pad).D.toTM.Q} {z : Bits}

theorem two_fail (l : rows (page D pad) U)
    (x : First (page D pad) U (order D pad) r)
    (w : Triple (pack D pad) (rule D) H r t m a v)
    (k : Twin (pack D pad) (rule D) H r t m v b z y)
    (u : contender (page D pad) U (order D pad) r c) :
    y∈prior U (order D pad) r ∧ z∈U ∧ rawTest (page D pad) c y=[true] ∧
      rawTest (page D pad) c z≠[true] ∧ order D pad r≤order D pad z := by
  have g : Cut.ghost (pack D pad) (rule D) 0 r :=
    ⟨t,lt_of_le_of_lt (Nat.zero_le _) w.later,m,a,v,w.decoded,w.step,w.who,w.head,w.danger,w.outside⟩
  have h := ahead l g k.check
  have ins := (l z).mpr ((show z.length=trialBitLength 2 (pack D pad).w from k.length).trans
    (packet_length _ _).symm)
  obtain ⟨C,rfl,_,q⟩ := readout l x w u
  have p := u.2 _ h
  have blocked : rawTest (page D pad) C.encode z≠[true] := by
    intro ok
    exact (mirror_iff k.data k.check ((Cut.worker _ _ _ _).mp p)).mp
      ((Cut.worker _ _ _ _).mp ok) (said q)
  exact ⟨h,ins,p,blocked,le_of_not_gt (fun eq => blocked
    (u.2 z (Finset.mem_filter.mpr ⟨ins,eq⟩)))⟩

theorem together_false (h : Stop.Codec (pack D pad)) (l : rows (page D pad) U)
    (x : First (page D pad) U (order D pad) r)
    (w : Triple (pack D pad) (rule D) H r t m a v) :
    ∃ z y : Bool → Bits, Function.Injective z ∧ Function.Injective y ∧
    ∀ b, Twin (pack D pad) (rule D) H r t m v b (z b) (y b) ∧
      y b∈prior U (order D pad) r ∧ z b∈U ∧ order D pad r≤order D pad (z b) ∧
      ∀ c, contender (page D pad) U (order D pad) r c →
        rawTest (page D pad) c (y b)=[true] ∧ rawTest (page D pad) c (z b)≠[true] := by
  obtain ⟨z,y,i,j,f⟩ := double h w
  obtain ⟨c,s,d⟩ := x.fits_before
  refine ⟨z,y,i,j,fun b => ?_⟩
  obtain ⟨g,k,_,_,p⟩ := two_fail (c:=c) l x w (f b) ⟨s,d⟩
  exact ⟨f b,g,k,p,fun _ u => by
    obtain ⟨_,_,e,v,_⟩ := two_fail l x w (f b) u
    exact ⟨e,v⟩⟩

end
end KnotRoundTrip.Next.Shore.Pivot

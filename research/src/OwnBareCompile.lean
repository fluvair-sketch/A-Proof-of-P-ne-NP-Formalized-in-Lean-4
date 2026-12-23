import OwnBarePanel
import OwnNeedleCompile

/-! A family in the original raw format. This time even the
center is an actual circuit. One changed separator replaces its
control-only test by the clipped guard with the missing head pair. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits NativeFits)
open Quant
open Needle (pins data reserve available)
open Slice.Bank (Ready lower quotient)
open scoped Classical
noncomputable section

def program (D : RawCircuit) (s b T i : ℕ) : RawCircuit :=
  (D++reserve s)++(if T=0 then pile s (2^b) else blocks s (2^b) (T/2^b) i)

variable {P : Packet} {D C E : RawCircuit} {b T s i w : ℕ}
  {x : Bits} {v : Bool}

theorem count (D : RawCircuit) (s b T i : ℕ) (clock : T<2^(b+b)) :
    (program D s b T i).length=D.length+s+1+2*2^b := by
  unfold program
  rw [List.length_append,List.length_append,reserve,List.length_append,List.length_replicate]
  split
  · rw [pile_length];simp;omega
  rw [block_length _ _ _ _ (quotient b clock)]
  simp;omega

theorem view (wf : D.TopologicallyWellFormed x.length) (len : x.length+D.length=s)
    (big : 4≤s) (get : NativeJoin.stores D x i v) (b T : ℕ) :
    RawCircuit.evalAux? (program D s b T i) x.toArray=some (values D s b T v x).toArray := by
  have l := (Needle.count wf).trans len
  have old := Needle.append (Needle.saved wf) (Needle.pad l (by omega))
  unfold program values voltage
  split
  · exact Needle.append old (quiet _ l big)
  exact Needle.append old (deposit _ _ l big (Needle.pinValue get))

theorem valid (wf : D.TopologicallyWellFormed w) (len : w+D.length=s)
    (big : 4≤s) (hi : i<s) (b T : ℕ) :
    (program D s b T i).TopologicallyWellFormed w := by
  let z := List.replicate w false
  have h : z.length=w := List.length_replicate
  have hw : D.TopologicallyWellFormed z.length := h.symm ▸ wf
  have u := NativeJoin.from_pool (x:=z) hw (show i<z.length+D.length by rw [h,len];exact hi)
  have t := Needle.top (view hw ((congrArg (· + D.length) h).trans len) big u b T)
  rw [h] at t
  exact t

def overhead (D : TMDesc) := 2*cost D+18

private theorem charged {k n : ℕ} (size : D.length≤n+cost P.D*(P.w+2^b+1))
    (avail : Native.width P.w+D.length=s) (clock : T<2^(b+b))
    (fee : E.length≤7*(2^b+1)) :
    (program D s b T k++E).length≤2*n+overhead P.D*(P.w+2^b+1) := by
  rw [List.length_append,count _ _ _ _ _ clock,overhead,Nat.add_mul,Nat.mul_assoc]
  unfold Native.width at avail
  have pos := Nat.two_pow_pos b
  omega

def budget (P : Packet) (b : ℕ) (C : RawCircuit) :=
  2*C.length+overhead P.D*(P.w+2^b+1)

def GoodCode (P : Packet) (amount : ℕ) (G : RawCircuit) :=
  G.WellFormed (Native.width P.w) ∧ G.length≤amount

theorem compile (P : Packet) (Q : P.D.toTM.Q → Prop) (H b : ℕ)
    (l : b≤P.w) (fit : P.D.w<P.w) (clock : H<2^(b+b))
    (C : RawCircuit) (wf : C.WellFormed (Native.width P.w)) :
    ∃ B, GoodCode P (budget P b C) B ∧ Controls P Q B ∧
      ∀ t<H, ∃ G i, GoodCode P (budget P b C) G ∧
        Needle.Flip G.encode B.encode i ∧ Needle.Reads P C G (t+1) := by
  let S := Bus.panel P.D P.w
  obtain ⟨D,g,guard,price⟩ := prepare P Q b C l fit wf
  let s := Native.width P.w+D.length
  have big : 4≤s := by unfold s Native.width;omega
  obtain ⟨E,ok,fee,agree⟩ := shared P Q b C D g guard
  have use (T : ℕ) (small : T≤H) :
      ∃ i<s, GoodCode P (budget P b C) (program D s b T i++E) ∧
        ∀ t m a v, NativeFits P.w t m a →
          (inv P (program D s b T i++E) t m a v=true ↔
            if T=0 then Q m.state else inv P C t m a v=true ∧ t≤T ∧
              ¬(t=T ∧ a=Slice.heads m)) := by
    obtain ⟨i,cheap,read⟩ := g.low (T%2^b) (Nat.mod_lt _ (Nat.two_pow_pos _))
    have topT := small.trans_lt clock
    let W := program D s b T i
    have top : W.TopologicallyWellFormed (Native.width P.w) := valid g.top rfl big cheap b T
    have len : 2*s+1+2*2^b=Native.width P.w+W.length := by
      rw [show W.length=D.length+s+1+2*2^b from count _ _ _ _ _ topT]
      unfold s;omega
    have works := Needle.attach top len ok
    have bill : (W++E).length≤budget P b C := charged (P:=P) price rfl topT fee
    refine ⟨i,cheap,⟨works,bill⟩,fun t m a v fits => ?_⟩
    let x : Bus.Reading P.D P.w := ⟨t,m,a,v,fits⟩
    have pre : D.TopologicallyWellFormed (S.bits x).length := by rw [S.size];exact g.top
    have total : (S.bits x).length+D.length=s := by rw [S.size];rfl
    have y := view pre total big (read x) b T
    change Binary.observe (W++E) (S.bits x)=true ↔ _
    rw [Binary.observe,show (W++E).eval? (S.bits x)=_ from Needle.eval y ok.1]
    exact agree x T topT
  obtain ⟨i,_,good,yes⟩ := use 0 (Nat.zero_le _)
  refine ⟨_,good,fun t m a v h => yes t m a v h,fun t h => ?_⟩
  obtain ⟨k,lo,legal,pass⟩ := use (t+1) h
  exact ⟨_,place (D++reserve s) E s (2^b) ((t+1)/2^b) k,legal,
    bits (D++reserve s) E s _ _ _ big (quotient b (lt_of_le_of_lt h clock)) lo,
    fun _ _ _ _ hit => pass _ _ _ _ hit⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.view
#print axioms CoastlineQ.Own.Bare.compile

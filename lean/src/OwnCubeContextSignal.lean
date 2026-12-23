import OwnCubeContextCarry

/-! The zero vector is a deliberate second evaluation of the
same rule. No claim is made that the given circuits actually
return zero on the true terminal query. The forbidden record
changes only the last symbol, preserving the entire other prefix. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Pinned (GoodAt)
open Quant
open scoped Classical
noncomputable section

variable {ι : Type} {f : Rule ι} {P : Packet} {n t : ℕ} {r : Bits} {p : Cfg 1 P.D.toTM.Q}

def testPair : Addr := Tickets.two (.work 0) (.out 1)
def trueValues (P : Packet) (p : Cfg 1 P.D.toTM.Q) : Ink := fun i => viewCell p (testPair i)
def wrong (P : Packet) (p : Cfg 1 P.D.toTM.Q) : Ink :=
  Tickets.two (trueValues P p 0) Γ.one

theorem distinct : Function.Injective testPair := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

theorem fit (codec : Stop.Codec P) : ∀ i, addressAtMost (2^P.w-1) (testPair i) := by
  have little : 1<2^P.w := Nat.one_lt_two_pow ((Nat.zero_le _).trans_lt codec.fit).ne'
  intro i; fin_cases i
  · exact Nat.zero_le _
  exact Nat.le_sub_one_of_lt little

def zero (ι : Type) : ι → Bool := fun _ => false

theorem zero_reads (rule : Reliable P n f) (large : 7≤n^3)
    (off : ∀ a, decodeTrialBits (k:=2) P.w P.state r≠some (.initial a)) :
    GoodAt P (sectionAt P f (zero ι)) r := by
  let D : ι → RawCircuit := fun _ => Saturation.Byte.tiny false
  have paid : Paid P n D := fun _ =>
    ⟨(Saturation.Byte.formed false _).1,(Saturation.Byte.size _).trans_le large⟩
  have hold (i) : GoodAt P (inv P (D i)) r := by
    unfold GoodAt testTrialBits
    cases dec : decodeTrialBits (k:=2) P.w P.state r with
    | none => rfl
    | some z =>
      cases z with
      | initial a => exact (off a dec).elim
      | closure t m a v => exact Saturation.Byte.keep P false t m a v
      | forbid t m a v =>
        change testTrial P.D.toTM P.cfg P.d (inv P (Saturation.Byte.tiny false)) (.forbid t m a v)=true
        simp only [testTrial,Saturation.Byte.constant,Bool.not_false,ite_self]
  have agree : sectionAt P f (zero ι)=mix P f D := by
    funext t m a v
    simp only [sectionAt,mix,D,Saturation.Byte.constant]
    rfl
  rw [agree]
  exact rule D paid r hold

theorem deny (rule : Reliable P n f) (large : 7≤n^3) (codec : Stop.Codec P)
    (clock : t≤P.d) (halt : p.state=P.D.toTM.qhalt) :
    sectionAt P f (zero ι) t (viewMeta p) testPair (wrong P p)=false := by
  obtain ⟨r,_,dec⟩ := Stop.spelling codec t (viewMeta p) testPair (wrong P p) (fit codec)
  have active : Stop.clip P.w t≤P.d ∧ (Stop.project P.w (viewMeta p)).state=P.D.toTM.qhalt ∧
      distinctB testPair=true ∧ dangerB testPair (wrong P p)=true :=
    ⟨(Stop.clipLe _ _).trans clock,halt,(distinctB_correct _).mpr distinct,
      (dangerB_correct _ _).mpr ⟨1,rfl,rfl⟩⟩
  have ok := zero_reads (r:=r) rule large (by intro a e;cases Option.some.inj (e.symm.trans dec))
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,testTrial,ite_eq_left active,
    Bool.not_eq_true',sectionAt] at ok
  rw [sectionAt,←Stop.sameQuery P.D P.w]
  exact ok

def actualKey (P : Packet) (t : ℕ) (p : Cfg 1 P.D.toTM.Q) :=
  query P.D P.w t (viewMeta p) testPair (trueValues P p)
def dangerKey (P : Packet) (t : ℕ) (p : Cfg 1 P.D.toTM.Q) :=
  query P.D P.w t (viewMeta p) testPair (wrong P p)

def Signal (P : Packet) (f : Rule ι) (t : ℕ) (p : Cfg 1 P.D.toTM.Q) :=
  let a := actualKey P t p
  let b := dangerKey P t p
  a.length=width P.w ∧ b.length=width P.w ∧ a≠b ∧
    a.take (width P.w-2)=b.take (width P.w-2) ∧
    f a (zero ι)=true ∧ f b (zero ι)=false

theorem signal (rule : Reliable P n f) (large : 7≤n^3) (codec : Stop.Codec P)
    (clock : t≤P.d) (halt : p.state=P.D.toTM.qhalt)
    (on : Carries P f t p (zero ι)) : Signal P f t p := by
  have good : f (actualKey P t p) (zero ι)=true := on _ distinct (fit codec)
  have bad : f (dangerKey P t p) (zero ι)=false := deny rule large codec clock halt
  refine ⟨fixed _ _ _,fixed _ _ _,fun e => Bool.false_ne_true
    (bad.symm.trans ((congrArg (fun w => f w (zero ι)) e.symm).trans good)),?_,good,bad⟩
  let h := typedInvHeader P.D P.w t (viewMeta p) ++
    (keepAddressBits P.w (testPair 0) ++ keepAddressBits P.w (testPair 1)) ++
    initialValueBits (trueValues P p 0)
  have size : h.length=width P.w-2 := by
    simp only [h,List.length_append,head_size,address_size,val_size,width]
    omega
  have a : actualKey P t p=h++initialValueBits (trueValues P p 1) := by
    simp only [actualKey,format,h,List.append_assoc]
  have b : dangerKey P t p=h++initialValueBits (wrong P p 1) := by
    simp only [dangerKey,format,h,List.append_assoc,show wrong P p 0=trueValues P p 0 from rfl]
  rw [a,b,List.take_left' size,List.take_left' size]

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.zero_reads
#print axioms CoastlineQ.Own.Cube.Context.signal

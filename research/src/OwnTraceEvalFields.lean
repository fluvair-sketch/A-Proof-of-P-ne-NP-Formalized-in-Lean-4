import OwnTraceEvalFP

/-! The short query is compared with a wider live table. All five
header fields are zero-extended separately, including the elapsed time.
Both tape tags survive and both address lookups are independent. -/
namespace CoastlineQ.Own.TraceEval
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety (slotSlice leftPad leftPad_toBits)
open ControlLang (Bits snapshot fetch)
open KnotRoundTrip.Next.Coast
open Native (Meta Addr Ink query NativeFits viewMeta viewCell)
noncomputable section

variable {D : TMDesc} {w W t s : ℕ} {m : Meta D.toTM.Q} {a : Addr} {v : Ink}
  {c : Cfg 1 D.toTM.Q}

theorem queryHeader (D : TMDesc) (w t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    let r := query D w t m a v
    slotSlice r 0 w = Nat.toBits w t ∧ slotSlice r w w = Nat.toBits w m.state.val ∧
    slotSlice r (2*w) w = Nat.toBits w m.inputHead ∧
    slotSlice r (3*w) w = Nat.toBits w m.workHead ∧
    slotSlice r (4*w) w = Nat.toBits w m.outHead := by
  let tmp : Cfg 1 D.toTM.Q :=
    ⟨m.state,⟨m.inputHead,fun _ => .blank⟩,fun _ => ⟨m.workHead,fun _ => .blank⟩,
      ⟨m.outHead,fun _ => .blank⟩⟩
  let rest := (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1))
  have hdr := ControlLang.readHeader [] rest D w t tmp
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hdr
  dsimp only
  rw [Native.format,List.append_assoc]
  exact hdr

theorem fields_exact (wide : D.w<w) (fit : NativeFits w t m a) (le : w ≤ W) (v : Ink) :
    fields w W (query D w t m a v) = Native.typedInvHeader D W t m := by
  have pad (n : ℕ) (small : n<2^w) : leftPad W (Nat.toBits w n) = Nat.toBits W n := by
    rw [leftPad_toBits _ (by rw [Nat.length_toBits];exact le),Nat.fromBits_toBits small]
  have state : m.state.val < 2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ m.state.isLt) (Nat.pow_lt_pow_right (by decide) wide)
  obtain ⟨t0,q,i,h,o⟩ := queryHeader D w t m a v
  simp only [fields,field,Nat.zero_mul,Nat.one_mul,t0,q,i,h,o,pad _ fit.1,pad _ state,
    pad _ fit.2.1,pad _ fit.2.2.1,pad _ fit.2.2.2.1,Native.typedInvHeader]

private theorem pickBits {r rest : Bits} {j n : ℕ} {tag : Bool}
    (drop : r.drop j = (tag :: Nat.toBits w n) ++ rest)
    (small : n<2^w) (room : 2^w≤W) :
    pick w W j r = if tag then W+n else n := by
  have top : r[j]? = some tag := calc
    r[j]? = (r.drop j)[0]? := (List.getElem?_drop (xs:=r) (i:=j) (j:=0)).symm
    _ = ((tag :: Nat.toBits w n) ++ rest)[0]? := congrArg (fun b : Bits => b[0]?) drop
    _ = some tag := rfl
  have bits : slotSlice r (j+1) w = Nat.toBits w n := by
    rw [slotSlice,←List.drop_drop,drop]
    exact List.take_left' (Nat.length_toBits _ _)
  simp only [pick,number,top,Option.getD_some,bits,Nat.fromBits_toBits small,
    min_eq_left (small.le.trans room)]

private theorem oneCell {r rest : Bits} {j : ℕ} {u : Native.Writable}
    (drop : r.drop j = Native.keepAddressBits w u ++ rest)
    (small : Native.addressAtMost (2^w-1) u) (room : 2^w≤W) (D : TMDesc)
    (s : ℕ) (c : Cfg 1 D.toTM.Q) :
    fetch W (snapshot D W s c) (pick w W j r) = Native.initialValueBits (viewCell c u) := by
  have pos := Nat.two_pow_pos w
  have compat (l : Γ) :
      PNPBlueprint.FixedAlternation.NativeSafety.initialValueBits l = Native.initialValueBits l := by
    cases l <;> rfl
  cases u with
  | work n =>
    change n≤2^w-1 at small
    rw [Native.keepAddressBits] at drop
    rw [pickBits drop (by omega) room]
    change fetch W (snapshot D W s c) n = _
    rw [ControlLang.fetch_snapshot _ _ _ _ (by unfold ControlLang.slots;omega),
      ControlLang.address,ite_eq_left (by omega),compat]
    rfl
  | out n =>
    change n≤2^w-1 at small
    rw [Native.keepAddressBits] at drop
    rw [pickBits drop (by omega) room]
    change fetch W (snapshot D W s c) (W+n) = _
    rw [ControlLang.fetch_snapshot _ _ _ _ (by unfold ControlLang.slots;omega),
      ControlLang.address,ite_eq_right (by omega),Nat.add_sub_cancel_left,compat]
    rfl

theorem twoCells (fit : NativeFits w t m a) (room : 2^w≤W) (v : Ink)
    (s : ℕ) (c : Cfg 1 D.toTM.Q) :
    let r := query D w t m a v
    let y := snapshot D W s c
    (slotSlice r (7*w+2) 4 =
      fetch W y (pick w W (5*w) r) ++ fetch W y (pick w W (6*w+1) r)) ↔
    ∀ j, v j = viewCell c (a j) := by
  intro r y
  let x := Native.keepAddressBits w (a 0)
  let z := Native.keepAddressBits w (a 1)
  let l := Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1)
  have lx : x.length=w+1 := Native.address_size _
  have lz : z.length=w+1 := Native.address_size _
  have ll : l.length=4 := by unfold l;rw [List.length_append,Native.val_size,Native.val_size]
  have e : r.drop (5*w)=x ++ (z ++ l) := by
    unfold r
    rw [Native.format,List.append_assoc,List.drop_left' (Native.head_size m),List.append_assoc]
  have e' : r.drop (6*w+1)=z ++ l := by
    rw [show 6*w+1 = 5*w+(w+1) by omega,←List.drop_drop,e,List.drop_left' lx]
  have values : slotSlice r (7*w+2) 4 = l := by
    rw [slotSlice,show 7*w+2 = 6*w+1+(w+1) by omega,←List.drop_drop,e',
      List.drop_left' lz,List.take_of_length_le ll.le]
  have a0 := oneCell (u:=a 0) (rest:=z++l) e (fit.2.2.2.2 0) room D s c
  have a1 := oneCell (u:=a 1) (rest:=l) e' (fit.2.2.2.2 1) room D s c
  unfold y
  rw [values,a0,a1]
  constructor
  · intro eq j
    obtain ⟨u,h⟩ := Native.two (by rw [Native.val_size,Native.val_size]) eq
    fin_cases j
    · exact Native.symbols u
    · exact Native.symbols h
  · intro h
    unfold l
    rw [h 0,h 1]

theorem match_iff (wide : D.w<w) (fit : NativeFits w t m a) (room : 2^w≤W)
    (v : Ink) (actual : ControlLang.Fits D W s c) :
    matchAt w W (query D w t m a v) (snapshot D W s c) ↔
      t=s ∧ m=viewMeta c ∧ ∀ i, v i=viewCell c (a i) := by
  have cap : w≤W := Nat.lt_two_pow_self.le.trans room
  have head : (snapshot D W s c).take (5*W) =
      Native.typedInvHeader D W s (viewMeta c) := by
    rw [ControlLang.snapshot,List.append_assoc,List.take_left' (ControlLang.header_len _ _ _ _)]
    rfl
  have addr : ∀ i, Native.addressAtMost (2^W-1) (a i) := by
    intro i
    have h := fit.2.2.2.2 i
    have smaller := Nat.pow_le_pow_right (by decide : 0<2) cap
    cases e : a i <;> rw [e] at h <;> simp only [Native.addressAtMost] at h ⊢ <;> omega
  have huge := Nat.pow_le_pow_right (by decide : 0<2) cap
  have first : NativeFits W t m a :=
    ⟨fit.1.trans_le huge,fit.2.1.trans_le huge,fit.2.2.1.trans_le huge,fit.2.2.2.1.trans_le huge,addr⟩
  have second : NativeFits W s (viewMeta c) a :=
    ⟨ControlLang.fitsBinary actual.clock,ControlLang.fitsBinary actual.inp,
      ControlLang.fitsBinary actual.work,ControlLang.fitsBinary actual.out,addr⟩
  have both := twoCells fit room v s c
  dsimp only at both
  rw [matchAt,fields_exact wide fit cap,head,both]
  constructor
  · rintro ⟨h,v⟩
    have p := Native.fields actual.wide first second h
    exact ⟨p.1,p.2,v⟩
  · rintro ⟨rfl,rfl,k⟩
    exact ⟨rfl,k⟩

end
end CoastlineQ.Own.TraceEval
#print axioms CoastlineQ.Own.TraceEval.match_iff

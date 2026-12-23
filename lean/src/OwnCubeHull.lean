import OwnCubeInterval
import OwnCubeTwins

/-! A fixed byte string on equal-length pages. On the free words,
its success set is closed under taking a point in the numeric interval
whenever all two-coordinate projections are witnessed. The two
endpoint pages and the pair donors may all be different. -/
namespace CoastlineQ.Own.Cube.Hull
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Migrate
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {d e : ℕ} {w v c : Bits}

theorem sum (u v : Bits) :
    Nat.fromBitsLE (u++v)=Nat.fromBitsLE u + 2^u.length*Nat.fromBitsLE v := by
  induction u with
  | nil => simp [Nat.fromBitsLE,Nat.fromBits]
  | cons b u ih =>
    rw [List.cons_append,Nat.fromBitsLE_cons,Nat.fromBitsLE_cons,ih,List.length_cons,pow_succ]
    ring

theorem payload (page : Shore.page A d=Cylinder.code A w) : Shore.total A d=w++[true] := by
  have h := congrArg pairSnd page
  rw [layout,Cylinder.code,pairSnd_pair,pairSnd_pair] at h
  exact h

theorem number (page : Shore.page A d=Cylinder.code A w) :
    (Cylinder.desc A).length+d=Nat.fromBitsLE w + 2^w.length := by
  have h := congrArg Nat.fromBitsLE (payload A page)
  rw [Shore.total,Shore.suffix,List.length_append,List.length_replicate,
    Nat.fromBitsLE_bits,sum,show Nat.fromBitsLE [true]=1 by rfl,Nat.mul_one] at h
  exact h

theorem ordered (first : Shore.page A d=Cylinder.code A w)
    (second : Shore.page A e=Cylinder.code A v) (len : w.length=v.length) :
    d≤e ↔ Nat.fromBitsLE w≤Nat.fromBitsLE v := by
  have a := number A first
  have b := number A second
  rw [len] at a
  omega

theorem same (first : Shore.page A d=Cylinder.code A w)
    (second : Shore.page A e=Cylinder.code A v) (len : w.length=v.length) :
    Same A d e := by
  unfold Same
  rw [first,second,Cylinder.size,Cylinder.size,len]

theorem agrees (first : Shore.page A d=Cylinder.code A w)
    (second : Shore.page A e=Cylinder.code A v) (len : w.length=v.length)
    {i : ℕ} (eq : w[i]?=v[i]?) : ¬changed A d e i := by
  rw [changed,payload A first,payload A second]
  apply not_not.mpr
  by_cases small : i<w.length
  · rw [List.getElem?_append_left small,List.getElem?_append_left (small.trans_eq len),eq]
  have big := le_of_not_gt small
  rw [List.getElem?_append_right big,List.getElem?_append_right (len.symm.trans_le big),len]

def holds (A : TM k) (c w : Bits) :=
  ∃ d, Shore.page A d=Cylinder.code A w ∧ Bare.Valid (Shore.page A d) c

theorem yes (h : holds A c w) : Cylinder.code A w ∈ Shore.Q := by
  obtain ⟨d,eq,valid,fee,ok⟩ := h
  rw [←eq];exact (Shore.original _).mpr ⟨valid,c,fee,ok⟩

theorem tag (page : Shore.page A d=Cylinder.code A w) :
    holds A c w ↔ Bare.Valid (Shore.page A d) c := by
  constructor
  · rintro ⟨i,m,h⟩
    rw [page,←m];exact h
  exact fun ok => ⟨d,page,ok⟩

theorem all_rows (ok : Bare.Valid (Shore.page A d) c) :
    ∀ r, Shore.rawTest (Shore.page A d) c r=[true] := by
  obtain ⟨_,contract⟩ := Shore.contract
  intro r
  apply ((Shore.applies _ _ _).mp _).2
  by_cases size : r.length=Shore.width (Shore.page A d)
  · exact ok.2.2 _ size
  exact contract.off _ _ _ ok.1 size

theorem bytes (ok : Bare.Valid (Shore.page A d) c) : ∃ C : RawCircuit, c=C.encode :=
  Select.extract A d c (fun r _ _ => all_rows A ok r)

def Pattern (D : Bits → Prop) (w : Bits) :=
  (∃ u : Bits, u.length=w.length ∧ D u ∧ Nat.fromBitsLE u≤Nat.fromBitsLE w) ∧
  (∃ v : Bits, v.length=w.length ∧ D v ∧ Nat.fromBitsLE w≤Nat.fromBitsLE v) ∧
  ∀ i j : ℕ, ∃ y : Bits, y.length=w.length ∧ D y ∧ w[i]?=y[i]? ∧ w[j]?=y[j]?

set_option maxHeartbeats 750000 in
theorem close (page : Shore.page A d=Cylinder.code A w)
    (support : Pattern (holds A c) w) : holds A c w := by
  obtain ⟨⟨u,lu,⟨l,pl,okl⟩,lo⟩,⟨v,lv,⟨h,ph,okh⟩,hi⟩,parts⟩ := support
  obtain ⟨C,rfl⟩ := bytes A okl
  have lower := (ordered A pl page lu).mpr lo
  have upper := (ordered A page ph lv.symm).mpr hi
  have ml := same A page pl lu.symm
  have mh := same A page ph lv.symm
  have valid : Shore.page A d∈Shore.dom := NativeSafety.uniformCompactDomain_own A d
  have fee := okl.2.1.trans_eq (congrArg (fun x : ℕ => x^3) ml.symm)
  refine ⟨d,page,valid,fee,fun r _ => (demand_iff A d C r).mpr ?_⟩
  apply (imported A d C r).mp
  refine ⟨⟨l,lower,ml,all_rows A okl r⟩,⟨h,upper,mh,all_rows A okh r⟩,fun i j => ?_⟩
  obtain ⟨y,m,⟨q,pq,okq⟩,a,b⟩ := parts i j
  exact ⟨q,all_rows A okq r,same A page pq m.symm,
    agrees A page pq m.symm a,agrees A page pq m.symm b⟩

theorem exact (page : Shore.page A d=Cylinder.code A w) :
    holds A c w ↔ Pattern (holds A c) w :=
  ⟨fun h => ⟨⟨w,rfl,h,le_rfl⟩,⟨w,rfl,h,le_rfl⟩,fun _ _ => ⟨w,rfl,h,rfl,rfl⟩⟩,
    close A page⟩

end
end CoastlineQ.Own.Cube.Hull
#print axioms CoastlineQ.Own.Cube.Hull.close
#print axioms CoastlineQ.Own.Cube.Hull.exact

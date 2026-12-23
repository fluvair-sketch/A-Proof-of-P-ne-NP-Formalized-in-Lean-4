import QuantSide

/-! One fixed terminal lookup AND a fixed choice of inherited or
fresh output. Large means cofinal in the eligible family, not every
sufficiently large length. No formula/tree restriction is left. -/
namespace CoastlineQ.Quant.Side
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (width Bits)
open Scale
open scoped Classical
noncomputable section
variable {P : Packet} {D : TMDesc} {n : ℕ}
def multiplier (D : TMDesc) := 2*factor D
def threshold (D : TMDesc) := max 27 (450*factor D)

theorem enough (codec : Stop.Codec P) (start : Stop.safeStart P)
    (clock : P.w=2*n+3) (large : threshold P.D≤n)
    (each : ∀ i∈Stop.exits P.D.toTM, ∀ s, ∃ C, localOK P i s C ∧
      multiplier P.D*C.encode.length≤n^3) : Binary.works P n := by
  have positive : 0<multiplier P.D := by unfold multiplier factor Raw.factor;positivity
  let b := n^3 / multiplier P.D
  have single : ∀ i∈Stop.exits P.D.toTM, ∀ s, affordable P i s b := by
    intro i u s
    obtain ⟨C,h,l⟩ := each i u s
    exact ⟨C,h,(Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm];exact l)⟩
  obtain ⟨a,t⟩ := max_le_iff.mp large
  have cap : width P.w≤15*n := by rw [clock];unfold width;omega
  have square : multiplier P.D*(width P.w)^2≤n^3 := by
    calc
      _ ≤ multiplier P.D*(15*n)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
      _ = 450*factor P.D*(n*n) := by unfold multiplier;ring
      _ ≤ n*(n*n) := Nat.mul_le_mul_right _ t
      _ = n^3 := by ring
  obtain ⟨C,w,price,ok⟩ := all_parts codec start single
  have avail : multiplier P.D*b≤n^3 := Nat.mul_div_le _ _
  unfold multiplier at avail square
  rw [Nat.mul_assoc] at avail square
  rw [Nat.mul_add] at price
  exact ⟨C,⟨w,by omega⟩,ok⟩

def expensive (P : Packet) (n : ℕ) (k : QuantOrigin.Key P.D.toTM) (s : Bool) :=
  (∃ C, localOK P k s C) ∧
  ∀ C, localOK P k s C → n^3<multiplier P.D*C.encode.length

variable {X : Type} {F : Family D X}
def manyNo (F : Family D X) :=
  frequent (Scale.n F) fun x => ¬Binary.works (atPacket F x) (Scale.n F x)

theorem fixed (ok : Pressure.legal F) (arbitrary : manyNo F) :
    ∃ k∈Stop.exits D.toTM, ∃ s : Bool,
      frequent (Scale.n F) fun x => ¬Binary.works (atPacket F x) (Scale.n F x) ∧
        expensive (atPacket F x) (Scale.n F x) k s := by
  let pairs := Stop.exits D.toTM ×ˢ (Finset.univ : Finset Bool)
  let costly (x : X) (p : QuantOrigin.Key D.toTM × Bool) :=
    ¬Binary.works (atPacket F x) (Scale.n F x) ∧
      expensive (atPacket F x) (Scale.n F x) p.1 p.2
  have many : frequent (Scale.n F) (fun x => ∃ p∈pairs, costly x p) := by
    intro b
    obtain ⟨x,l,no⟩ := arbitrary (max b (threshold D))
    obtain ⟨codec,t⟩ := ok x
    have miss := mt (enough codec (Raw.start_safe t) rfl (max_le_iff.mp l).2) no
    push Not at miss
    obtain ⟨k,e,s,high⟩ := miss
    obtain ⟨C,y⟩ := Raw.finite codec t
    exact ⟨x,(max_le_iff.mp l).1,(k,s),Finset.mem_product.mpr ⟨e,Finset.mem_univ _⟩,
       no,⟨C,from_raw (y k) s⟩,high⟩
  obtain ⟨⟨k,s⟩,m,z⟩ := pin (Scale.n F) pairs costly many
  exact ⟨k,(Finset.mem_product.mp m).1,s,z⟩

/-- For the expensive side, every sufficiently cheap inductive
predicate has a genuine old-row counterexample of the fixed kind. -/
theorem exposed {k : QuantOrigin.Key P.D.toTM} {s : Bool}
    (high : expensive P n k s) {C : RawCircuit}
    (cheap : multiplier P.D*C.encode.length≤n^3)
    (wf : C.WellFormed (width P.w))
    (ind : Stop.inductiveOn P id (Raw.labels (width P.w) C)) :
    ∃ r, failAt P k s C r :=
  failed wf ind (fun e => not_lt.mpr cheap (high.2 _ e))

theorem one (P : Packet) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.encode.length=7 ∧
      Stop.inductiveOn P id (Raw.labels (width P.w) C) := by
  let g : RawGate := ⟨.or,0,0,false,true⟩
  let C : RawCircuit := [g]
  have w : C.WellFormed (width P.w) := by
    refine ⟨by simp [C],?_⟩
    intro i
    have h : i.val=0 := by have h : i.val<1 := i.isLt;omega
    rw [show i=⟨0,by decide⟩ from Fin.ext h]
    change 0<width P.w+0 ∧ 0<width P.w+0
    unfold width;omega
  have yes (x : Bits) (p : x.length=width P.w) : Binary.observe C x=true := by
    have l : 0<x.length := by rw [p];unfold width;omega
    have valid : RawCircuit.TopologicallyWellFormed x.length [] := by intro i;exact Fin.elim0 i
    have a := NativeJoin.original_bit valid (List.getElem?_eq_getElem l)
    have v := NativeJoin.output (NativeJoin.negative a a).2
    have same : C.eval? x=some true := by
      rw [show (x[0] || !x[0])=true by cases x[0] <;> rfl] at v
      exact v
    rw [Binary.observe,same];rfl
  have image {α : Type} (φ : Bits → α) (i : α) :
      i ∈ Stop.alphabet P φ ↔ ∃ x : Bits, x.length=width P.w ∧ φ x=i := by
    rw [Stop.alphabet,Finset.mem_image]
    simp only [KnotRoundTrip.Next.Coast.Native.words_iff]
  have e : Raw.labels (width P.w) C=Stop.alphabet P id := by
    ext x
    rw [Raw.mem,image]
    simp only [id_eq,exists_eq_right]
    exact ⟨And.left,fun z => ⟨z,yes x z⟩⟩
  exact ⟨C,w,rfl,e.symm ▸ Stop.top P id⟩

theorem no_source {k : QuantOrigin.Key P.D.toTM} {L : Language}
    (rel : Origin.reliable P.D.toTM L)
    (high : expensive P n k true) (room : multiplier P.D*7≤n^3) :
    overwrite P.D.toTM k ∧ k∉QuantOrigin.keys P.D.toTM L := by
  obtain ⟨C,w,l,t⟩ := one P
  obtain ⟨r,u⟩ := exposed high (by rw [l];exact room) w t
  have mark := final_write u
  refine ⟨mark,fun h => ?_⟩
  obtain ⟨go,proof⟩ := QuantOrigin.mem_keys.mp h
  exact Origin.excludes rel go proof mark

end
end CoastlineQ.Quant.Side
#print axioms CoastlineQ.Quant.Side.fixed
#print axioms CoastlineQ.Quant.Side.exposed
#print axioms CoastlineQ.Quant.Side.no_source

import QuantPressure

/-! Separate an activation of the output writer from a value left
over at address 1. The classification is by the *final* input to
the halt state. The two partial invariants can have unrelated DAGs. -/
namespace CoastlineQ.Quant.Side
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width)
open Raw
open scoped Classical
noncomputable section
variable {P : Packet} {k : QuantOrigin.Key P.D.toTM}
  {s : Bool} {C : RawCircuit} {b : ℕ}

/-- true: this transition writes the decision cell; false: the
previous value at that cell is retained. -/
def covers (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool) (a : Finset Bits) :=
  ∀ j m u v, Stop.fires P j m u v → Staged.key P m v=k → decide (m.outHead=1)=s →
    NativeJoin.prior (reader P id a) j m u v=true →
      Native.dangerB u (Staged.contents P m u v)=false
def localOK (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧
  Stop.inductiveOn P id (labels (width P.w) C) ∧
  covers P k s (labels (width P.w) C)
def affordable (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool) (b : ℕ) :=
  ∃ C : RawCircuit, localOK P k s C ∧ C.encode.length≤b

theorem from_raw (h : solves P k C) (a : Bool) : localOK P k a C :=
  ⟨h.1,h.2.1,fun j m u v step e _ => h.2.2 j m u v step e⟩

theorem gates (h : affordable P k s b) :
    ∃ G, localOK P k s G ∧ G.length≤Nat.sqrt (2*b) := by
  obtain ⟨C,⟨w,a,u⟩,l⟩ := h
  obtain ⟨D,d,q,eq⟩ := Prune.shrink w
  refine ⟨D,⟨d,?_,?_⟩,Nat.le_sqrt.mpr (q.trans (Nat.mul_le_mul_left _ l))⟩
  · rw [equal (P:=P) eq];exact a
  · rw [equal (P:=P) eq];exact u

private theorem sum_bound (w t b m : ℕ) (fee : m≤t+t+1) (low : t*t≤2*b) :
    Table.price (width w) m≤32*(b+(width w)^2) := by
  let W := width w
  have strong : 6≤W := by unfold W width;omega
  have quad : (W+t)^2≤4*(b+W^2) := by
    rcases le_total t W with l|l
    · nlinarith [Nat.mul_le_mul l l,Nat.mul_le_mul_left W l]
    · have mixed : 2*(t*W)≤t*t+W*W := by
        obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
        rw [e];nlinarith
      nlinarith
  calc
    Table.price W m ≤ 2*(W+m+2)^2 := by unfold Table.price;nlinarith
    _ ≤ 2*(2*(W+t))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 8*(W+t)^2 := by ring
    _ ≤ 8*(4*(b+W^2)) := Nat.mul_le_mul_left _ quad
    _ = 32*(b+W^2) := by ring

/-- Combine the two separately paid witnesses without requiring
common intermediate gates or a shared observation partition. -/
theorem merge (h : ∀ s, affordable P k s b) :
    fits P k (32*(b+(width P.w)^2)) := by
  obtain ⟨A,a,la⟩ := gates (h false)
  obtain ⟨B,r,lb⟩ := gates (h true)
  obtain ⟨C,w,count,e⟩ := conjunction a.1 r.1
  have eq : labels (width P.w) C=labels (width P.w) A ∩ labels (width P.w) B := by
    ext x
    rw [Finset.mem_inter,mem,mem,mem]
    by_cases l : x.length=width P.w
    · rw [e _ l,Bool.and_eq_true];tauto
    · exact iff_of_false (fun t => l t.1) (fun t => l t.1.1)
  have old : Stop.inductiveOn P id (labels (width P.w) C) := by
    rw [eq]
    intro row m
    by_contra n
    obtain ⟨x,none,force⟩ := Stop.grows P id _ m _ n
    exact none (Finset.mem_inter.mpr ⟨force _ Finset.inter_subset_left (a.2.1 _ m),
      force _ Finset.inter_subset_right (r.2.1 _ m)⟩)
  refine ⟨C,⟨w,old,?_⟩,?_⟩
  · intro j m u v step addr prev
    rw [eq] at prev
    cases side : decide (m.outHead=1) with
    | false => exact a.2.2 _ _ _ _ step addr side (monotone _ _ Finset.inter_subset_left _ _ _ _ prev)
    | true => exact r.2.2 _ _ _ _ step addr side (monotone _ _ Finset.inter_subset_right _ _ _ _ prev)
  · have cost : C.encode.length≤Table.price (width P.w) C.length :=
      RawCircuit.encode_length_le _ _ _ rfl w.2
    exact cost.trans (sum_bound _ (Nat.sqrt (2*b)) b _ (by omega) (Nat.sqrt_le _))

def factor (D : TMDesc) := 33*Raw.factor (Stop.exits D.toTM).card
theorem all_parts (codec : Stop.Codec P) (beginning : Stop.safeStart P)
    (h : ∀ k∈Stop.exits P.D.toTM, ∀ s, affordable P k s b) :
    whole P (factor P.D*(b+(width P.w)^2)) := by
  have full : parts P (32*(b+(width P.w)^2)) := fun k m => merge (h k m)
  obtain ⟨C,w,l,g⟩ := backward codec beginning full
  refine ⟨C,w,l.trans ?_,g⟩
  rw [factor, Nat.mul_comm 33, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  omega

def overwrite (M : TM 1) (q : QuantOrigin.Key M) :=
  (M.δ q.1 q.2.1 (fun _ => q.2.2.1) q.2.2.2).2.2.1.toΓ=Γ.one

/-- A witnessed failure at a prescribed descriptor. The witness
is a literal, decodable original row, not a fresh synthetic state. -/
def failAt (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool) (C : RawCircuit)
    (r : Bits) :=
  r∈rows P ∧ ∃ j m a v, Native.decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v) ∧
    Stop.fires P j m a v ∧ Staged.key P m v=k ∧ decide (m.outHead=1)=s ∧
    NativeJoin.prior (reader P id (labels (width P.w) C)) j m a v=true ∧
    Native.dangerB a (Staged.contents P m a v)=true

theorem failed (wf : C.WellFormed (width P.w)) (ok : Stop.inductiveOn P id (labels (width P.w) C))
    (bad : ¬localOK P k s C) : ∃ r, failAt P k s C r := by
  have no : ¬covers P k s (labels (width P.w) C) := fun v => bad ⟨wf,ok,v⟩
  unfold covers at no
  push Not at no
  obtain ⟨j,m,a,v,u,e,same,old,wrong⟩ := no
  obtain ⟨r,l,dec⟩ := u.1
  exact ⟨r,l,j,m,a,v,dec,u,e,same,old,by simpa using wrong⟩

theorem inherited {r : Bits} (bad : failAt P k false C r) :
    ∃ j m a v, Native.decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v) ∧
      m.outHead≠1 ∧ ∃ i, a i=Native.Writable.out 1 ∧ v (.inl i)=Γ.one := by
  obtain ⟨_,j,m,a,v,h,_,_,eq,_,danger⟩ := bad
  have miss : m.outHead≠1 := of_decide_eq_false eq
  obtain ⟨i,slot,one⟩ := (Native.dangerB_correct _ _).mp danger
  refine ⟨_,_,_,_,h,miss,i,slot,?_⟩
  unfold Staged.contents at one
  rw [slot,Native.nextCell] at one
  split at one
  · rename_i t
    exact (miss t.2.symm).elim
  · exact one

theorem final_write {r : Bits} (bad : failAt P k true C r) : overwrite P.D.toTM k := by
  obtain ⟨_,j,m,a,v,_,_,e,eq,_,danger⟩ := bad
  have hit : m.outHead=1 := of_decide_eq_true eq
  obtain ⟨i,slot,one⟩ := (Native.dangerB_correct _ _).mp danger
  unfold Staged.contents at one
  rw [slot,Native.nextCell] at one
  split at one
  · rw [← e];exact one
  · rename_i t
    exact (t ⟨by omega,hit.symm⟩).elim

end
end CoastlineQ.Quant.Side
#print axioms CoastlineQ.Quant.Side.merge
#print axioms CoastlineQ.Quant.Side.all_parts
#print axioms CoastlineQ.Quant.Side.inherited
#print axioms CoastlineQ.Quant.Side.final_write

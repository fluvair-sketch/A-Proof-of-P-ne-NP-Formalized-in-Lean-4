import QuantRaw
import QuantSplice
import QuantPrune

/-! Combine arbitrary raw circuits, including shared gates. Inputs
are not duplicated. The final price is evaluated after relocation of
the absolute unary parent references, not by adding the old lengths. -/
namespace CoastlineQ.Quant.Raw
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (width Bits invariantOfCode)
open scoped Classical
noncomputable section
variable {P : Packet} {ι : Type} {w b n : ℕ} {C D : RawCircuit}

theorem conjunction (a : C.WellFormed w) (b : D.WellFormed w) :
    ∃ R : RawCircuit, R.WellFormed w ∧ R.length≤C.length+D.length+1 ∧
      ∀ x : Bits, x.length=w →
        Binary.observe R x=(Binary.observe C x && Binary.observe D x) := by
  obtain ⟨R,v,k,h⟩ := Splice.combine a b .and false false
  refine ⟨R,v,k,fun x l => ?_⟩
  have eq := h x l
  simpa [Binary.observe,RawGate.eval] using eq

theorem disjunction (a : C.WellFormed w) (b : D.WellFormed w) :
    ∃ R : RawCircuit, R.WellFormed w ∧ R.length≤C.length+D.length+1 ∧
      ∀ x : Bits, x.length=w →
        Binary.observe R x=(Binary.observe C x || Binary.observe D x) := by
  obtain ⟨R,v,k,h⟩ := Splice.combine a b .or false false
  refine ⟨R,v,k,fun x l => ?_⟩
  have eq := h x l
  simpa [Binary.observe,RawGate.eval] using eq

theorem many (pos : 0<w) (S : Finset ι) (C : ι → RawCircuit)
    (h : ∀ i∈S, (C i).WellFormed w ∧ (C i).length≤b) :
    ∃ A : RawCircuit, A.WellFormed w ∧ A.length≤S.card*(b+1)+1 ∧
      ∀ x : Bits, x.length=w →
        (Binary.observe A x=true ↔ ∀ i∈S, Binary.observe (C i) x=true) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨H,T,v⟩ := render w .tru pos (by simp [Groups.legal,BoolFormula.vars])
    exact ⟨_,H,by rw [Finset.card_empty,Nat.zero_mul,T];exact le_rfl,
      fun x l => by rw [v _ l];simp [BoolFormula.eval]⟩
  | @insert i S fresh ih =>
    obtain ⟨A,u,k,v⟩ := ih (fun j m => h _ (Finset.mem_insert_of_mem m))
    obtain ⟨z,q⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨R,wf,e,out⟩ := conjunction z u
    refine ⟨R,wf,?_,fun x l => ?_⟩
    · rw [Finset.card_insert_of_notMem fresh,Nat.add_mul,Nat.one_mul];omega
    · rw [out _ l,Bool.and_eq_true,v x l,Finset.forall_mem_insert]

theorem close (codec : Stop.Codec P) (c : C.WellFormed (width P.w)) :
    ∃ R : RawCircuit, R.WellFormed (width P.w) ∧
      R.length≤C.length+64*(P.w+1)+4 ∧
      Stop.agree P (invariantOfCode (k:=2) P.D P.w R)
        (Stop.wired P id (labels (width P.w) C)) := by
  obtain ⟨E,we,ke,ve⟩ := terminal_controls P codec.fit true
  obtain ⟨F,wf,kf,vf⟩ := terminal_controls P codec.fit false
  obtain ⟨B,wb,kb,vb⟩ := conjunction we c
  obtain ⟨R,wr,kr,vr⟩ := disjunction wf wb
  refine ⟨R,wr,by omega,?_⟩
  intro t m a v small
  let x := Native.query P.D P.w t m a v
  have len : x.length=width P.w := Native.fixed _ _ _
  change Binary.observe R x=
    (if m.state=P.D.toTM.qhalt then !(Native.dangerB a v)
      else value id (labels (width P.w) C) x)
  rw [vr x len,vb x len,observe len]
  unfold x
  rw [ve t m a v small,vf t m a v small]
  split
  · cases Native.dangerB a v <;> rfl
  · simp

theorem meet_iff {α : Type} (φ : Bits → α) (u : QuantOrigin.Key P.D.toTM → Finset α) (x : α) :
    x∈Stop.meetAll P φ u ↔
      (∃ y : Bits, y.length=width P.w ∧ φ y=x) ∧ ∀ i∈Stop.exits P.D.toTM, x∈u i := by
  rw [Stop.meetAll,Finset.mem_filter,Stop.alphabet,Finset.mem_image]
  simp only [Native.words_iff]

theorem splice (codec : Stop.Codec P) (start : Stop.safeStart P)
    (each : ∀ i∈Stop.exits P.D.toTM, fitsGates P i b) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧
      C.length≤(Stop.exits P.D.toTM).card*(b+1)+64*(P.w+1)+5 ∧
      ∀ r∈rows P, Native.clears P.D P.w P.d P.cfg P.state C r := by
  have pick (i : QuantOrigin.Key P.D.toTM) :
      ∃ C, i∈Stop.exits P.D.toTM → solves P i C ∧ C.length≤b := by
    by_cases m : i∈Stop.exits P.D.toTM
    · obtain ⟨C,x⟩ := each i m
      exact ⟨_,fun _ => x⟩
    · exact ⟨[],fun h => (m h).elim⟩
  choose G valid using pick
  let keys := Stop.exits P.D.toTM
  let sets := fun i => labels (width P.w) (G i)
  have global := Stop.intersect (φ:=id) start sets (fun i m => (valid i m).1.2)
  obtain ⟨A,w,k,v⟩ := many (by unfold width;omega : 0<width P.w) keys G
    (b:=b) (fun i m => ⟨(valid i m).1.1,(valid i m).2⟩)
  have union : labels (width P.w) A=Stop.meetAll P id sets := by
    ext x
    rw [mem,meet_iff]
    have e : (∃ y : Bits, y.length=width P.w ∧ id y=x) ↔ x.length=width P.w := by simp
    rw [e]
    apply and_congr_right
    intro l
    rw [v x l]
    exact forall_congr' fun i => imp_congr Iff.rfl (by rw [show sets i=labels _ _ from rfl,mem,
      and_iff_right l])
  obtain ⟨R,ok,le,same⟩ := close codec w
  refine ⟨R,ok,by unfold keys at k;omega,fun r m => ?_⟩
  rw [Native.clears,Stop.test_eq same,union]
  exact global r m

theorem gates (codec : Stop.Codec P) (start : Stop.safeStart P)
    (each : ∀ i∈Stop.exits P.D.toTM, fitsGates P i b)
    (budget : Table.price (width P.w)
      ((Stop.exits P.D.toTM).card*(b+1)+64*(P.w+1)+5)≤n^3) :
    Binary.works P n := by
  obtain ⟨C,w,l,g⟩ := splice codec start each
  exact ⟨C,⟨w,(RawCircuit.encode_length_le _ _ C rfl w.2).trans
    ((Table.mono l).trans budget)⟩,g⟩

theorem lighten {i : QuantOrigin.Key P.D.toTM} (h : fits P i (b*b/2)) :
    fitsGates P i b := by
  obtain ⟨C,⟨w,ok⟩,cost⟩ := h
  obtain ⟨D,wf,sq,eq⟩ := Prune.shrink w
  have bound : D.length≤b := by
    by_contra! gt
    have large := Nat.mul_self_lt_mul_self gt
    omega
  exact ⟨D,⟨wf,by rw [equal (P:=P) eq];exact ok⟩,bound⟩

def localBudget (n k : ℕ) := Rate.share n k * Rate.share n k / 2

theorem exact_price (codec : Stop.Codec P) (start : Stop.safeStart P)
    (clock : P.w=2*n+3) (big : 1024≤n)
    (room : 64*((Stop.exits P.D.toTM).card+1)≤n*Nat.sqrt n)
    (extra : 64*(P.w+1)+5≤Rate.share n (Stop.exits P.D.toTM).card)
    (each : ∀ i∈Stop.exits P.D.toTM, fits P i (localBudget n (Stop.exits P.D.toTM).card)) :
    Binary.works P n := by
  let k := (Stop.exits P.D.toTM).card
  have bound : ∀ i∈Stop.exits P.D.toTM, fitsGates P i (Rate.share n k) :=
    fun i m => lighten (each i m)
  apply gates codec start bound
  have formula : width P.w=14*n+27 := by rw [clock];unfold width;omega
  rw [formula]
  change Table.price (14*n+27) (k*(Rate.share n k+1)+64*(P.w+1)+5)≤n^3
  change 64*(P.w+1)+5≤Rate.share n k at extra
  by_cases pos : 0<k
  · apply le_trans _ (Rate.bound big pos room extra)
    apply Table.mono;omega
  · have e : k=0 := by omega
    rw [e,Nat.zero_mul,Nat.zero_add]
    apply le_trans _ (Native.fee big).2
    apply Table.mono
    rw [e,Rate.share] at extra
    unfold Native.limit
    omega

end
end CoastlineQ.Quant.Raw
#print axioms CoastlineQ.Quant.Raw.splice
#print axioms CoastlineQ.Quant.Raw.lighten
#print axioms CoastlineQ.Quant.Raw.exact_price

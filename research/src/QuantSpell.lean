import QuantStopCodec

/-! Replace the payload of an existing native KEEP. Even a partial,
noninjective state decoder is sufficient: the tag and the five scalar
fields are copied bit for bit. No extra time step or coordinate is
required to fit the width. -/
namespace CoastlineQ.Quant.Stop
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native

variable {P : Packet} {r : Bits} {t : ℕ} {m : Meta P.D.toTM.Q}
  {a : Addr} {v : Fin 2 ⊕ Bool → Γ}

theorem workBound (old : decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v)) :
    m.workHead < 2^P.w := by
  rw [(closure_decoded_original_fields _ _ _ _ _ _ old).2.2.2.1,readNatField]
  exact (Nat.fromBits_lt_pow_length _).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

private theorem shape (old : decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v)) :
    r.length = trialBitLength 2 P.w ∧ readNatField r 0 2 = 1 := by
  unfold decodeTrialBits at old
  split at old
  · contradiction
  · rename_i size
    refine ⟨not_ne_iff.mp size,?_⟩
    dsimp only at old
    split at old
    · simp at old
    · assumption
    · cases e : P.state (readNatField r (2+P.w) P.w) <;> simp [e,Option.bind] at old
    · contradiction

private theorem fixedField (head tail : Bits) (i n : ℕ) (fit : i+n ≤ head.length) :
    readNatField (head ++ tail) i n = readNatField head i n := by
  unfold readNatField
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega)]

private theorem addrBits (z rest : Bits) (w i n : ℕ) (tag : Bool)
    (drop : z.drop i = (tag :: Nat.toBits w n) ++ rest) (lt : n < 2^w) :
    z[i]?.getD false = tag ∧ readNatField z (i+1) w = n := by
  have at_i : z[i]? = some tag := calc
    z[i]? = (z.drop i)[0]? := (List.getElem?_drop (xs:=z) (i:=i) (j:=0)).symm
    _ = ((tag :: Nat.toBits w n) ++ rest)[0]? := congrArg (fun b : Bits => b[0]?) drop
    _ = some tag := rfl
  refine ⟨by rw [at_i];rfl,?_⟩
  rw [readNatField,←List.drop_drop,drop]
  change Nat.fromBits ((Nat.toBits w n ++ rest).take w) = n
  have keep : (Nat.toBits w n ++ rest).take w = Nat.toBits w n :=
    List.take_left' (Nat.length_toBits _ _)
  rw [keep,Nat.fromBits_toBits lt]

private theorem address {z rest : Bits} {w : ℕ} (i : Fin 2) {x : Writable}
    (drop : z.drop (2+5*w+i.val*(w+1)) = keepAddressBits w x ++ rest)
    (fit : addressAtMost (2^w-1) x) : initialAddr w z i = x := by
  have pos := Nat.two_pow_pos w
  unfold initialAddr
  dsimp only
  cases x with
  | work n =>
    change n ≤ 2^w-1 at fit
    obtain ⟨h,k⟩ := addrBits z rest w _ n false drop (by omega)
    rw [h,k];rfl
  | out n =>
    change n ≤ 2^w-1 at fit
    obtain ⟨h,k⟩ := addrBits z rest w _ n true drop (by omega)
    rw [h,k];rfl

private def letters (p : Fin 2 ⊕ Bool → Γ) : Bits :=
  initialValueBits (p (.inl 0)) ++ (initialValueBits (p (.inl 1)) ++
    (initialValueBits (p (.inr false)) ++ (initialValueBits (p (.inr true)) ++ [])))

private theorem firstPair (s : Γ) (tail : Bits) :
    (initialValueBits s ++ tail).take 2 = initialValueBits s :=
  List.take_left' (val_size s)

private theorem skipPair (s : Γ) (tail : Bits) (n : ℕ) :
    ((initialValueBits s ++ tail).drop (2+n)).take 2 = (tail.drop n).take 2 := by
  rw [←List.drop_drop,←val_size s,List.drop_left,val_size]

private theorem letter (p : Fin 2 ⊕ Bool → Γ) (j : Fin 2 ⊕ Bool) :
    ((letters p).drop (2*rowIndex j)).take 2 = initialValueBits (p j) := by
  unfold letters
  cases j with
  | inl i =>
    fin_cases i
    · exact firstPair _ _
    · exact (skipPair _ _ 0).trans (firstPair _ _)
  | inr b =>
    cases b
    · exact (skipPair _ _ 2).trans ((skipPair _ _ 0).trans (firstPair _ _))
    · exact (skipPair _ _ 4).trans ((skipPair _ _ 2).trans ((skipPair _ _ 0).trans (firstPair _ _)))

private theorem oldLetters {z : Bits} {w : ℕ} {p : Fin 2 ⊕ Bool → Γ}
    (drop : z.drop (2+5*w+2*(w+1)) = letters p) :
    closureOldAddressed (k:=2) w z = p := by
  funext j
  unfold closureOldAddressed closureOldSymbol readNatField
  rw [←List.drop_drop,drop,letter]
  cases p j <;> rfl

private theorem parse {w : ℕ} {Q : Type} {st : ℕ → Option Q} {z : Bits} {q : Q}
    (len : z.length = trialBitLength 2 w) (tag : readNatField z 0 2 = 1)
    (state : st (readNatField z (2+w) w) = some q) :
    decodeTrialBits (k:=2) w st z = some (.closure (readNatField z 2 w)
      ⟨q,readNatField z (2+2*w) w,readNatField z (2+3*w) w,readNatField z (2+4*w) w⟩
      (initialAddr w z) (closureOldAddressed w z)) := by
  unfold decodeTrialBits
  rw [ite_eq_right (not_ne_iff.mpr len)]
  dsimp only
  rw [tag]
  simp only [state,Bind.bind,Option.bind]
  rfl

/-- The original raw tag, time, encoded state and three head fields
are retained, including their maximal representable values. -/
theorem recode_prefix (old : decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v))
    (u : Addr) (p : Fin 2 ⊕ Bool → Γ) (bound : ∀ i, addressAtMost (2^P.w-1) (u i)) :
    ∃ z ∈ rows P, z.take (2+5*P.w) = r.take (2+5*P.w) ∧
      decodeTrialBits (k:=2) P.w P.state z = some (.closure t m u p) := by
  obtain ⟨len,tag⟩ := shape old
  obtain ⟨time,state,ih,wh,oh,_,_⟩ := closure_decoded_original_fields _ _ _ _ _ _ old
  let h := r.take (2+5*P.w)
  let x := keepAddressBits P.w (u 0)
  let y := keepAddressBits P.w (u 1)
  let z := h ++ (x ++ (y ++ letters p))
  have lh : h.length = 2+5*P.w := by
    rw [show h = r.take (2+5*P.w) from rfl,List.length_take,len,trialBitLength]
    omega
  have lx : x.length = P.w+1 := address_size _
  have ly : y.length = P.w+1 := address_size _
  have size : z.length = trialBitLength 2 P.w := by
    simp only [z,List.length_append,lh,lx,ly,letters,val_size,List.length_nil,trialBitLength]
    omega
  have first : z.take (2+5*P.w) = h := by
    unfold z
    rw [←lh,List.take_left]
  have field (i n : ℕ) (fit : i+n ≤ 2+5*P.w) : readNatField z i n = readNatField r i n := by
    have use : i+n ≤ h.length := by rw [lh];exact fit
    have prev := fixedField h (r.drop (2+5*P.w)) i n use
    rw [show h ++ r.drop (2+5*P.w) = r from List.take_append_drop _ _] at prev
    exact (fixedField h _ i n use).trans prev.symm
  have d0 : z.drop (2+5*P.w) = x ++ (y ++ letters p) := by
    unfold z
    rw [←lh,List.drop_left]
  have d1 : z.drop (2+5*P.w+(P.w+1)) = y ++ letters p := by
    rw [←List.drop_drop,d0,←lx,List.drop_left]
  have d2 : z.drop (2+5*P.w+2*(P.w+1)) = letters p := by
    rw [show 2+5*P.w+2*(P.w+1) = 2+5*P.w+(P.w+1)+(P.w+1) by omega,
      ←List.drop_drop,d1,←ly,List.drop_left]
  have adr : initialAddr (k:=2) P.w z = u := by
    funext i
    fin_cases i
    · refine address (rest:=y ++ letters p) 0 ?_ (bound 0)
      simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
      exact d0
    · refine address (rest:=letters p) 1 ?_ (bound 1)
      simp only [Fin.val_one,Nat.one_mul]
      exact d1
  have tag' := (field 0 2 (by omega)).trans tag
  have state' : P.state (readNatField z (2+P.w) P.w) = some m.state := by
    rw [field (2+P.w) P.w (by omega),state]
  refine ⟨z,size,first,?_⟩
  rw [parse size tag' state',adr,oldLetters d2,
    field 2 P.w (by omega),field (2+2*P.w) P.w (by omega),
    field (2+3*P.w) P.w (by omega),field (2+4*P.w) P.w (by omega),
    ←time,←ih,←wh,←oh]

theorem recode (old : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (u : Addr) (p : Fin 2 ⊕ Bool → Γ) (bound : ∀ i, addressAtMost (2^P.w-1) (u i)) :
    ∃ z ∈ rows P, decodeTrialBits (k:=2) P.w P.state z=some (.closure t m u p) := by
  obtain ⟨z,len,_,dec⟩ := recode_prefix old u p bound
  exact ⟨z,len,dec⟩

end CoastlineQ.Quant.Stop
#print axioms CoastlineQ.Quant.Stop.workBound
#print axioms CoastlineQ.Quant.Stop.recode_prefix
#print axioms CoastlineQ.Quant.Stop.recode

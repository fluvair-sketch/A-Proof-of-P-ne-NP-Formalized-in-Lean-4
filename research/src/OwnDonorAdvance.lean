import OwnWitnesses
import OwnDonorHead

/-! A joint donation really advances through the same native
row. Distinct padding changes the long tape, so equality of the
one input letter actually read is proved explicitly. -/
namespace CoastlineQ.Own.Witnesses
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Lineage
open NativeJoin (Old)
open Donors (Slot)
open scoped Classical
noncomputable section

variable {j : ℕ} {A : TM j} {x : Qualified A} {U : Qualified A → Prop}
    {t : ℕ} {m : Meta (machine A).toTM.Q} {a : Addr} {v : Old} {r : Ink}

theorem radius (fam : Family A x U) (p : havePair A U t m a r) :
    metaAtMost (length A x+1+t) m := by
  obtain ⟨y,⟨h,path,e⟩,_⟩ := p
  have size := Motion.natural path (Size.initial A y) le_rfl
  have here : Motion.ctrl (machine A).toTM (packet A y).cfg t=m := e.symm
  rw [here,fam.same y h] at size
  exact size

theorem cast (fam : Family A x U) (time : t≤(packet A x).d)
    (p : havePair A U t m a r) : Stop.project (packet A x).w m=m := by
  obtain ⟨i,w,o⟩ := radius fam p
  have space := Size.spare A x
  rw [Stop.project,Stop.clip,Stop.clip,Stop.clip,
    Nat.fromBits_toBits (i.trans_lt (by omega : length A x+1+t<2^(packet A x).w)),
    Nat.fromBits_toBits (w.trans_lt (by omega : length A x+1+t<2^(packet A x).w)),
    Nat.fromBits_toBits (o.trans_lt (by omega : length A x+1+t<2^(packet A x).w))]

theorem actual_advance (norm : Reset.marked A) (fam : Family A x U)
    (go : m.state≠(machine A).toTM.qhalt) (distinct : Function.Injective a)
    (sound : Consistent (extendAddr m a) v) (s : together A U t m a v) :
    havePair A U (t+1) (Staged.after (packet A x) m v) a (Staged.contents (packet A x) m a v) := by
  obtain ⟨y,⟨mem,path,header⟩,old⟩ := s
  have value : (packet A y).cfg.input.cells m.inputHead=
      (packet A x).cfg.input.cells m.inputHead := by
    have letter := DonorHead.shared A norm x y (fam.positive x fam.here) (fam.positive y mem) path
    have base := TM.input_cells_eq_of_reachesIn path
    rw [base] at letter
    rw [header]
    exact letter
  have next := actualTraceAdvance (machine A).toTM (packet A y).cfg (t+1)
    (by decide : 0<2) t (Nat.lt_succ_self _) m a v go distinct sound (fun f _ _ =>
      ⟨_,(probeExact_iff _ _ _ _).mpr path,header,fun i => (old (f i)).symm⟩)
  apply real mem
  unfold Staged.after Staged.contents NativeJoin.future
  simp only [nextMeta,nextCell,value] at next
  exact next

theorem safe (A : TM j) (U : Qualified A → Prop) (d : ℕ) :
    RejectsHaltOne (machine A).toTM d (havePair A U) := by
  intro t le m halt a v inj bad hit
  obtain ⟨y,_,s⟩ := actual hit
  obtain ⟨T,g,path,h,no⟩ := (Own.legal A y).2.trace
  exact actualTraceRejectsHaltOne (machine A).toTM _ _ d T path h no t le m halt a v inj bad s

def Gap (A : TM j) (x : Qualified A) (U : Qualified A → Prop) :=
  ∃ t<(packet A x).d, ∃ m a v,
    m.state≠(machine A).toTM.qhalt ∧ Function.Injective a ∧ Consistent (extendAddr m a) v ∧
      pairwise A U t m a v ∧ mixed A U t m a v ∧
      ¬havePair A U (t+1) (Staged.after (packet A x) m v) a (Staged.contents (packet A x) m a v)

theorem advance (norm : Reset.marked A) (fam : Family A x U) (no : ¬Gap A x U) :
    LocalAdvance (machine A).toTM (packet A x).cfg.input.cells (packet A x).d (havePair A U) := by
  intro t l m a v go distinct sound h
  by_contra fail
  have old := visits h sound
  exact no ⟨t,l,m,a,v,go,distinct,sound,old,incompatible sound old
    (fun all => fail (actual_advance norm fam go distinct sound all)),fail⟩

theorem pair_ok (norm : Reset.marked A) (fam : Family A x U)
    {y z : Qualified A} (few : ∀ p, U p → p=y ∨ p=z) : ¬Gap A x U := by
  rintro ⟨t,_,m,a,v,g,i,s,h,_,bad⟩
  exact bad (actual_advance norm fam g i s (at_most_two few s h))

def Reader (A : TM j) (x : Qualified A) (U : Qualified A → Prop) (G : RawCircuit) :=
  ∀ t m a v, NativeFits (packet A x).w t m a →
    (inv (packet A x) G t m a v=true ↔ havePair A U t m a v)

theorem install {G : RawCircuit} (norm : Reset.marked A) (fam : Family A x U)
    (reader : Reader A x U G) (no : ¬Gap A x U) :
    ∀ z∈rows (packet A x), clears (machine A) (packet A x).w (packet A x).d
      (packet A x).cfg (packet A x).state G z := by
  intro z _
  apply anyLocalGuard_all_original_rows (machine A).toTM (packet A x).cfg _ _ _ _
    (inv (packet A x) G) (havePair A U) (Size.initial A x) (Size.spare A x) _
    (advance norm fam no) (safe A U _) _ z
  · intro a
    exact ⟨x,⟨fam.here,.zero,rfl⟩,fun _ => rfl⟩
  intro t m a v l
  exact (reader _ _ _ _ l).trans ⟨fun h => ⟨radius fam h,h⟩,fun h => h.2⟩

theorem star_or_price {G : RawCircuit} {τ B : ℕ} (norm : Reset.marked A)
    (fam : Family A x U) (lock : Contest.Lock A x τ B) (reader : Reader A x U G) :
    Gap A x U ∨ B<G.encode.length := by
  by_cases h : Gap A x U
  · exact .inl h
  exact .inr (Contest.price_all A x lock (install norm fam reader h))

end
end CoastlineQ.Own.Witnesses
#print axioms CoastlineQ.Own.Witnesses.actual_advance
#print axioms CoastlineQ.Own.Witnesses.pair_ok
#print axioms CoastlineQ.Own.Witnesses.star_or_price

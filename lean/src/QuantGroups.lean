import QuantCauses

/-! A second exchange, now without a common finite observation map.
Group all problematic rows by the actual transition lookup, with one
additional class for a carried ONE. These classes are fixed before the
packet, duration, candidates, old rows and chosen protection schedule.
Independent local predicates may use completely different information. -/
namespace CoastlineQ.Quant.Groups
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native (Bits Meta Trial decodeTrialBits)
open NativeJoin (Stage Loc Old)
open QuantOrigin (Key keys)
open scoped Classical
noncomputable section

abbrev Index (M : TM 1) := Option (Key M)
def possible (M : TM 1) : Finset (Key M) :=
  (Finset.univ.erase M.qhalt) ×ˢ (Finset.univ : Finset (Γ × Γ × Γ))
def jobs (M : TM 1) (L : Language) : Finset (Index M) :=
  insert none (((possible M) \ keys M L).image some)

theorem contains (M : TM 1) (L : Language) : none∈jobs M L :=
  Finset.mem_insert_self _ _

theorem member {M : TM 1} {L : Language} (k : Key M) :
    some k∈jobs M L ↔ k.1≠M.qhalt ∧ k∉keys M L := by
  simp only [jobs,Finset.mem_insert,Finset.mem_image,Finset.mem_sdiff,
    possible,Finset.mem_product,Finset.mem_erase,Finset.mem_univ,and_true,
    Option.some.injEq,reduceCtorEq,false_or]
  constructor
  · rintro ⟨u,h,rfl⟩;exact h
  · exact fun h => ⟨k,h,rfl⟩

theorem count (M : TM 1) (L : Language) :
    (jobs M L).card+(keys M L).card = 64*(Fintype.card M.Q-1)+1 := by
  have all : keys M L ⊆ possible M := fun _ e =>
    Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨(QuantOrigin.mem_keys.mp e).1,Finset.mem_univ _⟩,
      Finset.mem_univ _⟩
  have l : (possible M).card=64*(Fintype.card M.Q-1) := by
    have letters : Fintype.card (Γ × Γ × Γ)=64 := by
      rw [Fintype.card_prod,Fintype.card_prod,show Fintype.card Γ=4 by decide]
    rw [possible,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Finset.card_univ,letters,Nat.mul_comm]
  have no : none∉((possible M) \ keys M L).image some := by simp
  rw [jobs,Finset.card_insert_of_notMem no,Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.card_sdiff_of_subset all]
  have := Finset.card_le_card all
  omega

variable (P : Packet) (on : Stage P.D.toTM.Q)
def risk (i : Index P.D.toTM) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Old) :=
  match i with
  | none => Feedback.carried P.D.toTM on t m a v
  | some k => k=Staged.key P m v ∧ (∃ j : Fin 2, a j = KnotRoundTrip.Next.Coast.Native.Writable.out m.outHead) ∧
      Feedback.writesOne P.D.toTM P.cfg m v

def inductionRows (s : Finset Bits) := ∀ r∈rows P, Staged.duty P id on r s
def protects (s : Finset Bits) (i : Index P.D.toTM) :=
  ∀ r∈rows P, ∀ t m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) →
    Staged.live P id on s t m a v → ¬risk P on i t m a v
def good (s : Finset Bits) (i : Index P.D.toTM) :=
  inductionRows P on s ∧ protects P on s i

variable {P on} {L : Language} {s : Finset Bits} {i : Index P.D.toTM}

theorem separate (h : ∀ r∈rows P, Staged.passes P id on r s) (i : Index P.D.toTM) :
    good P on s i := by
  refine ⟨fun r v => Staged.paid_head _ _ _ (h r v),?_⟩
  intro r l t m a v dec live e
  let empty : QuantOrigin.Table P.D.toTM := ⟨∅⟩
  apply Staged.covered (h r l) empty t m a v dec live
  cases i with
  | none => exact Or.inl e
  | some k =>
    obtain ⟨_,pos,mark⟩ := e
    exact Or.inr ⟨pos,mark,by simp [QuantOrigin.hit,empty]⟩

variable {M : TM 1}

/-- One actual simultaneous intersection. No concatenation of
long proof witnesses and no new guess on the next row. -/
def fuse (M : TM 1) (L : Language) (F : Index M → Finset Bits) :=
  (F none).filter fun x => ∀ i∈jobs M L, x∈F i

theorem all {F : Index M → Finset Bits} {x : Bits} :
    x∈fuse M L F ↔ ∀ i∈jobs M L, x∈F i := by
  rw [fuse,Finset.mem_filter]
  exact ⟨And.right,fun t => ⟨t _ (contains M L),t⟩⟩

theorem combine (timing : Staged.Timing P on) (rel : Origin.reliable P.D.toTM L)
    (F : Index P.D.toTM → Finset Bits) (each : ∀ i∈jobs P.D.toTM L, good P on (F i) i) :
    ∀ r∈rows P, Staged.passes P id on r (fuse P.D.toTM L F) := by
  intro r l
  have sub (i) (h : i∈jobs P.D.toTM L) : fuse P.D.toTM L F ⊆ F i :=
    fun _ u => all.mp u _ h
  have head : Staged.duty P id on r (fuse P.D.toTM L F) := by
    by_contra no
    obtain ⟨k,absent,forced⟩ := Staged.grows P id on r l _ no
    exact absent (all.mpr (fun i h => forced _ (sub i h) ((each i h).1 r l)))
  obtain ⟨T,basis⟩ := QuantOrigin.optimal P.D.toTM L
  by_contra failure
  obtain ⟨t,m,a,v,dec,live,unpaid⟩ := Staged.locate timing rel basis.toExact head failure
  have resolve (i : Index P.D.toTM) (h : i∈jobs P.D.toTM L) :
      ¬risk P on i t m a v :=
    (each i h).2 r l _ _ _ _ dec (Staged.larger_live (sub i h) live)
  rcases unpaid with old|⟨touch,mark,missing⟩
  · exact resolve none (contains _ _) old
  · let k := Staged.key P m v
    have notReal : k∉keys P.D.toTM L := mt (QuantOrigin.hit_iff basis.toExact k).mpr missing
    exact resolve (some k) ((member _).mpr ⟨live.2.1,notReal⟩) ⟨rfl,touch,mark⟩

/-- At unlimited semantic cost this is an equivalence, not an
extra assumption of one global model. The paid version is separate. -/
theorem exchange (timing : Staged.Timing P on) (rel : Origin.reliable P.D.toTM L) :
    Staged.total P id on ↔ ∀ i∈jobs P.D.toTM L, ∃ s, good P on s i := by
  constructor
  · exact fun ⟨s,h⟩ i _ => ⟨s,separate h i⟩
  · intro h
    have one (i : Index P.D.toTM) : ∃ s, i∈jobs P.D.toTM L → good P on s i := by
      by_cases v : i∈jobs P.D.toTM L
      · obtain ⟨s,p⟩ := h i v;exact ⟨s,fun _ => p⟩
      · exact ⟨∅,fun e => (v e).elim⟩
    choose F ok using one
    exact ⟨_,combine timing rel F ok⟩

end
end CoastlineQ.Quant.Groups
#print axioms CoastlineQ.Quant.Groups.count
#print axioms CoastlineQ.Quant.Groups.combine
#print axioms CoastlineQ.Quant.Groups.exchange

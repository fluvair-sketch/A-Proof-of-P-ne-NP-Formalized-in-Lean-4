import OwnCubePaint

/-! Fix the first row before selecting seven more. Each chosen time
rules out at most three times. The resulting eight original rows
admit every Boolean pattern with a single legal circuit per pattern. -/
namespace CoastlineQ.Own.Cube.Paint
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant Quant.Early
open PNP.Replay (Slot)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {E j : ℕ}

private theorem active_row (A : TM j) (x : Qualified A) {t : ℕ} {r : Bits}
    (real : Slice.Critical A x t r) :
    ∃ m a v, Coast.Native.decodeTrialBits (k := 2) (packet A x).w
      (packet A x).state r = some (.closure t m a v) ∧
      Staged.active (packet A x) t m a v := by
  obtain ⟨m,a,v,dec⟩ := Slice.decoded A x real
  obtain ⟨_,_,G,_,_,_,only⟩ := real
  refine ⟨m,a,v,dec,?_⟩
  let P := packet A x
  have fail := mt (Slice.worker A x G r).mpr ((only.2.2 r).mpr rfl)
  change ¬ Coast.Native.testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r = true at fail
  rw [Coast.Native.testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition] at fail
  exact Classical.byContradiction (fun inactive => fail (fun h _ => (inactive h).elim))

theorem spacing (time : Slot E → ℕ) (inj : Function.Injective time)
    (wide : 5 ≤ E) (i : Slot E) :
    ∃ e : Corner ↪ Slot E, e Weave.OddCube.origin = i ∧
      ∀ a b, time (e a) ≠ time (e b) + 1 := by
  have many : 32 ≤ (Finset.univ.image time).card := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_right (show 0 < 2 by decide) wide
  have grow (m : ℕ) (le : m ≤ 7) : ∃ S : Finset (Slot E), S.card = m+1 ∧ i ∈ S ∧
      ∀ a ∈ S, ∀ b ∈ S, time a ≠ time b + 1 := by
    induction m with
    | zero => exact ⟨{i},by simp⟩
    | succ m ih =>
      obtain ⟨S,card,hit,apart⟩ := ih (by omega)
      let up := fun k => time k + 1
      let down := fun k => time k - 1
      let bad := S.image time ∪ S.image up ∪ S.image down
      have bound : bad.card ≤ 3*S.card := by
        have a := Finset.card_union_le (S.image time) (S.image up)
        have b := Finset.card_union_le (S.image time ∪ S.image up) (S.image down)
        have c : (S.image time).card ≤ S.card := Finset.card_image_le
        have d : (S.image up).card ≤ S.card := Finset.card_image_le
        have f : (S.image down).card ≤ S.card := Finset.card_image_le
        unfold bad
        omega
      have room : ¬ Finset.univ.image time ⊆ bad := by
        intro sub
        have := Finset.card_le_card sub
        omega
      obtain ⟨t,old,ok⟩ := Finset.not_subset.mp room
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp old
      have fresh : x ∉ S := fun hx => ok (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem time hx)))
      have left (k) (hk : k ∈ S) : time x ≠ time k + 1 := by
        intro eq
        exact ok (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k,hk,eq.symm⟩)))
      have right (k) (hk : k ∈ S) : time k ≠ time x + 1 := by
        intro eq
        exact ok (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k,hk,by unfold down; omega⟩))
      refine ⟨insert x S,by rw [Finset.card_insert_of_notMem fresh,card],
        Finset.mem_insert_of_mem hit,fun a ha b hb => ?_⟩
      rcases Finset.mem_insert.mp ha with ax | ina <;>
        rcases Finset.mem_insert.mp hb with bx | inb
      · rw [ax,bx]; omega
      · rw [ax]; exact left _ inb
      · rw [bx]; exact right _ ina
      exact apart _ ina _ inb
  obtain ⟨S,card,hit,apart⟩ := grow 7 le_rfl
  have size : Fintype.card Corner ≤ Fintype.card ↥S := by
    simp [Corner,Fintype.card_prod,Fintype.card_bool,card]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let v : ↥S := ⟨i,hit⟩
  let z := e.trans (Equiv.swap (e Weave.OddCube.origin) v).toEmbedding
  have atOrigin : z Weave.OddCube.origin = v := Equiv.swap_apply_left _ _
  exact ⟨⟨fun k => (z k).val,fun _ _ h => z.injective (Subtype.ext h)⟩,
    congrArg Subtype.val atOrigin,fun a b => apart _ (z a).property _ (z b).property⟩

def Realizes (b : Port.Board E) (e : Corner ↪ Slot E) :=
  ∀ g : Corner → Bool, ∃ C : RawCircuit,
    C.WellFormed (Coast.Native.width (2*b.page.length+3)) ∧
    C.encode.length ≤ b.page.length^3 ∧
    ∀ k, (Feedback.Native.demand b.page C.encode (b.row (e k)) ↔ g k = true)

theorem around (A : TM j) (x : Qualified A) (b : Port.Board E)
    (origin : Port.Origin A x b) (wide : 5 ≤ E) (large : ample 1 0 ≤ length A x)
    (i : Slot E) :
    ∃ e : Corner ↪ Slot E, e Weave.OddCube.origin = i ∧ Realizes b e := by
  obtain ⟨page,time,inj,single⟩ := origin
  obtain ⟨e,atOrigin,apart⟩ := spacing time inj wide i
  refine ⟨e,atOrigin,fun g => ?_⟩
  have rows := fun k : Corner => active_row A x (single (e k)).2.2
  obtain ⟨C,wf,fee,tests⟩ := realize A x (fun k => b.row (e k)) (fun k => time (e k))
    rows (inj.comp e.injective) apart large g
  rw [page]
  exact ⟨C,wf,fee,tests⟩

end
end CoastlineQ.Own.Cube.Paint
#print axioms CoastlineQ.Own.Cube.Paint.spacing
#print axioms CoastlineQ.Own.Cube.Paint.around

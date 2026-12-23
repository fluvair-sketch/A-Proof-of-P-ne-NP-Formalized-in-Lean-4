import OwnCubePlate

/-! Reserve the latest physical failure as the last alternative
of an exact-capacity dialogue. This fixes the otherwise unspecified
origin of the eight-check comparison. The dialogue uses the board
parameters; it is not a global program supplied with a hidden index. -/
namespace CoastlineQ.Own.Cube.Plate
open KnotRoundTrip.Next Feedback.Native
open Port PNP.Replay Bundle
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {E n u : ℕ} {m : Machines} {q : Process m}

theorem skip_one (b : Board E) (k : Slot E) (Q : W → W → Bool)
    (S : Finset (Slot E)) (skip : k∉S) (r : ℕ) (room : S.card≤r) :
    ∃ d : Dialogue Bool r 0, Port.Legal Q b.commonCNF.encode d ∧
      d.call b.base=b.row k ∧
      ∀ j∈insert k S, d.call (b.codes j).encode=b.row j := by
  induction r generalizing S with
  | zero =>
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero room)
    refine ⟨.stop (b.row k),trivial,rfl,fun j h => ?_⟩
    have eq : j=k := by simpa [empty] using h
    subst j;rfl
  | succ r ih =>
    by_cases someOne : S.Nonempty
    · obtain ⟨i,mem⟩ := someOne
      obtain ⟨d,legal,base,good⟩ := ih (S.erase i)
        (fun h => skip (Finset.mem_erase.mp h).2)
        (by rw [Finset.card_erase_of_mem mem];omega)
      let branch := fun v : Option Bool =>
        if v=some false then Dialogue.stop (r:=r) (h:=0) (b.row i) else d
      refine ⟨.read (b.site i) branch,?_,?_,?_⟩
      · intro x;unfold branch;split
        · trivial
        exact legal
      · rw [Dialogue.call,Dialogue.run]
        dsimp only [branch]
        rw [(b.single i).2.2.1,ite_eq_right (by decide : ¬(some true=some false))]
        exact base
      intro j h
      rw [Dialogue.call,Dialogue.run]
      dsimp only [branch]
      by_cases hit : j=i
      · rw [ite_eq_left (b.probe.mpr hit),hit];rfl
      rw [ite_eq_right (mt b.probe.mp hit)]
      apply good
      rcases Finset.mem_insert.mp h with eq|old
      · exact Finset.mem_insert.mpr (.inl eq)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hit,old⟩)
    refine ⟨.stop (b.row k),trivial,rfl,fun j h => ?_⟩
    have same := (Finset.mem_insert.mp h).resolve_right (fun inside => someOne ⟨j,inside⟩)
    subst j;rfl

theorem aim (b : Board E) (k : Slot E) (Q : W → W → Bool) :
    ∃ d : Dialogue Bool (2^E-1) 0, b.solves Q d ∧ d.call b.base=b.row k := by
  let S := (Finset.univ : Finset (Slot E)).erase k
  have count : S.card=2^E-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,Fintype.card_fin]
  obtain ⟨d,legal,base,good⟩ := skip_one b k Q S (Finset.notMem_erase k Finset.univ) _ count.le
  rw [show insert k S=Finset.univ from Finset.insert_erase (Finset.mem_univ _)] at good
  exact ⟨d,⟨legal,fun i => good _ (Finset.mem_univ _)⟩,base⟩

local notation "o" => Weave.OddCube.origin

theorem align {s : PNP.Weaving.Supply} {b : Board (3*u)} {x : Qualified m.A} {y : W}
    (h : Scale s m u x b y) (z : Record q m.A x.val b) :
    ∃ (d : Dialogue Bool (2^(3*u)-1) 0) (e : Corner ↪ Slot (3*u)),
      b.solves m.reader.answers d ∧ b.Balanced Finset.univ d ∧
      Meeting m b y d e ∧ e o=z.last := by
  have eq : 2^(3*u)=2^0*(2^(3*u)-1+1) := by
    rw [pow_zero,one_mul,Nat.sub_add_cancel (Nat.two_pow_pos _)]
  obtain ⟨d,works,last⟩ := aim b z.last m.reader.answers
  obtain ⟨balance,e,go⟩ := (h.all _ _ eq).2 _ works
  exact ⟨d,e,works,balance,go,b.distinct (go.test.same.symm.trans last)⟩

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.aim
#print axioms CoastlineQ.Own.Cube.Plate.align

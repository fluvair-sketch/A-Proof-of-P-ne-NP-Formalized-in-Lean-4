import OwnCubeBundleMain

/-! The terminal history, compared with the same home fact in
the topology argument. Its value drops on precisely one actual
output and remains zero there on every equal-length sibling.
Generation order and the clock encoded by a failed row are distinct. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open Saturation hiding W
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p r z : W} {T : Finset W} {m : Machines} {q : Process m} {n t u : ℕ}

theorem Alone.face (h : Alone p T z r) : agrees p z (T.erase r).toList := by
  refine ⟨h.2.1,fun w inside => ?_⟩
  obtain ⟨ne,held⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp inside)
  exact Classical.byContradiction fun bad => ne ((h.2.2 w held).mp bad)

theorem Alone.at_row (h : Alone p T z r) (w : W) (held : w∈T) :
    demand p z w ↔ w≠r := not_not.symm.trans (not_congr (h.2.2 w held))

theorem Alone.read (h : Alone p T z r) (w : W) :
    Drop.output (Drop.restrictTo p z (T.erase w))=1 ↔ w=r := by
  constructor
  · intro unit
    by_contra ne
    have loc : r∈T.erase w := Finset.mem_erase.mpr ⟨Ne.symm ne,h.1⟩
    rw [Drop.retained ((h.2.2 _ h.1).mpr rfl) loc] at unit
    exact Drop.nonunit unit
  intro same
  subst w
  rw [Drop.from_code h.face,Drop.words.1]

variable {j : ℕ} {M : TM j} {pad : ℕ} {x y : W} {C G : RawCircuit}

local notation "a[" k "]" => Trail.answer q.writer.fn q.reader.fn (Shore.page M pad) k
local notation "b[" k "]" => Trail.failure q.writer.fn q.reader.fn (Shore.page M pad) k

theorem head_slot (out : Output m q (Shore.page M pad) n T)
    (whereAt : Head.Meeting M pad T x y C G) :
    ∃ s<n, (forcedSet (Shore.page M pad)).card≤s ∧ b[s]=x ∧
      ∀ t<n, (Head.fact (Select.packet M pad) a[t] ↔ t≠s) ∧
        (Drop.output (Drop.restrictTo (Shore.page M pad) a[t] (T.erase x))=1 ↔ t=s) ∧
        Drop.output (Drop.restrictTo (Shore.page M pad) a[t] T)=0xd93 := by
  obtain ⟨s,h,eq⟩ := out.final.appears.mp whereAt.left
  have v : Shore.page M pad∈Shore.dom := NativeSafety.uniformCompactDomain_own M pad
  have opt := init_outside v (Drop.negative whereAt.core) (Head.spelling whereAt.head).1
  have notEarly : ¬s<(forcedSet (Shore.page M pad)).card := fun small =>
    opt (eq ▸ (out.phase _ h).1.mpr small)
  refine ⟨s,h,le_of_not_gt notEarly,eq,fun t ht => ?_⟩
  have info := (out.final.rows _ ht).2.1
  have same : x=b[t] ↔ t=s := by
    constructor
    · intro u
      exact (out.exact t ht s h).mp ((info.2.2 _ (out.final.rows s h).2.1.1).mpr
        (eq.trans u)) |>.symm
    intro same
    subst t
    exact eq.symm
  rw [←Head.answer_fact whereAt.head,info.at_row x whereAt.left,
    info.read x,Drop.whole whereAt.core info.2.1,Drop.words.2]
  exact ⟨not_congr same,same,rfl⟩

theorem across (out : Output m q (Shore.page M pad) n T)
    (whereAt : Head.Meeting M pad T x y C G) (must : z∈forcedSet (Shore.page M pad))
    (late : y≠z) :
    ∃ s<n, ∃ t<s, (forcedSet (Shore.page M pad)).card≤s ∧ t<(forcedSet (Shore.page M pad)).card ∧
      b[s]=x ∧ b[t]=z ∧ Fault (Shore.page M pad) a[t] z ∧
      demand (Shore.page M pad) a[s] y ∧ demand (Shore.page M pad) a[t] y ∧
      (∀ pad', Migrate.Same M pad pad' →
        ¬demand (Shore.page M pad') a[s] x ∧ demand (Shore.page M pad') a[t] x) ∧
      ((Head.fact (Select.packet M pad) a[t] → Head.fact (Select.packet M pad) a[s]) →
        agrees (Shore.page M pad) a[s] T.toList) := by
  obtain ⟨s,hs,order,xx,_⟩ := head_slot out whereAt
  obtain ⟨t,ht,early,zz,only⟩ := first_phase out must
  have small := (out.final.rows _ hs).2.1
  have other := (out.final.rows _ ht).2.1
  rw [xx] at small
  rw [zz] at other
  have v : Shore.page M pad∈Shore.dom := NativeSafety.uniformCompactDomain_own M pad
  have xz : x≠z := fun e => init_outside v (Drop.negative whereAt.core)
    (Head.spelling whereAt.head).1 (e.symm ▸ must)
  obtain ⟨l,r,off,on⟩ := Head.two_faces whereAt xz late small.face other.face
  refine ⟨s,hs,t,early.trans_le order,order,early,xx,zz,only,l,r,?_,
    Head.paste whereAt.head whereAt.left xz small.face other.face⟩
  intro pad' same
  rw [←Migrate.home_id M same whereAt.head,←Migrate.home_id M same whereAt.head,
    Head.answer_fact whereAt.head,Head.answer_fact whereAt.head]
  exact ⟨off,on⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.head_slot
#print axioms CoastlineQ.Own.Cube.Bundle.across

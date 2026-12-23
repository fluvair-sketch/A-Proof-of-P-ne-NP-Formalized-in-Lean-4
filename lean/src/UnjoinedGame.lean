import SeparateLegs
import ProjectedDensity

/-! A real cut in the quantifier game. A strategy may depend on the
incoming address. A list prepared with no knowledge of the address has
to cover every one of the 2^m disjoint stars. This remains true when a
single FP function can fill them all. -/
namespace BarrierRoundTrip.Stars
open Complexity
open ProjectedDensity (Witness)
open scoped Classical
noncomputable section

theorem apart (y : W) :
    y ∈ isolated ↔ ¬∀ a, vertex y a → ∃ w, edge y a w := by
  constructor
  · rintro ⟨a,v,miss⟩ full
    exact miss (full a v)
  · intro no
    by_contra none
    exact no (fun a v => Classical.byContradiction fun miss => none ⟨a,v,miss⟩)

theorem one_play {f g : W → W}
    (left : ∀ y ∈ isolated, vertex y (f y) ∧ ¬live y (f y))
    (right : ∀ y ∉ isolated, ∀ a, vertex y a → edge y a (g (pair y a))) (y : W) :
    y ∈ isolated ↔ vertex y (f y) ∧ ¬edge y (f y) (g (pair y (f y))) := by
  constructor
  · intro h
    exact ⟨(left _ h).1,fun e => (left _ h).2 ⟨_,e⟩⟩
  · rintro ⟨v,no⟩
    exact Classical.byContradiction fun h => no (right y h (f y) v)

def canonical (y : W) (m : ℕ) := pair (pairFst y) (List.replicate m true) = y

theorem at_length {y : W} {m : ℕ} (good : canonical y m) (a : Witness m) :
    vertex y (List.ofFn a) := by rw [vertex,List.length_ofFn];exact good

theorem differing {y : W} {m : ℕ} {Y : Type} {f : Witness m → Y} {d : Y → W}
    (ok : ∀ a, edge y (List.ofFn a) (d (f a))) : Function.Injective f := by
  intro a b eq
  apply List.ofFn_injective
  refine star (ok a) ?_
  rw [eq]
  exact ok b

theorem capacity {y : W} {m : ℕ} (good : canonical y m) (all : y ∉ isolated)
    {Y : Type} (f : Witness m → Y) :
    (∃ d : Y → W, ∀ a, edge y (List.ofFn a) (d (f a))) ↔ Function.Injective f := by
  constructor
  · rintro ⟨d,ok⟩
    exact differing (d:=d) ok
  · intro inj
    have live : ∀ a : Witness m, ∃ w, edge y (List.ofFn a) w := by
      intro a
      exact Classical.byContradiction (fun h => all ⟨_,at_length good a,h⟩)
    choose w h using live
    refine ⟨fun u => w (Function.invFun f u),fun a => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun inj]
    exact h a

theorem code_size {y : W} {m : ℕ} (good : canonical y m) (all : y ∉ isolated)
    (Y : Type) [Fintype Y] :
    (∃ (f : Witness m → Y) (d : Y → W), ∀ a, edge y (List.ofFn a) (d (f a))) ↔
      2^m ≤ Fintype.card Y := by
  have count : Fintype.card (Witness m) = 2^m := by simp [Witness]
  simp_rw [capacity good all]
  rw [← count]
  exact ⟨fun ⟨f,inj⟩ => Fintype.card_le_of_injective f inj,fun le => by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
    exact ⟨f,f.injective⟩⟩

def taut (m : ℕ) : SAT.CNF := [[SAT.Lit.pos 0,SAT.Lit.negVar 0,SAT.Lit.pos (8+m)]]
def demo (m : ℕ) := pair (taut m).encode (List.replicate m true)

theorem demonstration (m : ℕ) :
    canonical (demo m) m ∧ demo m ∉ isolated ∧
      ∀ a, vertex (demo m) a → edge (demo m) a (stem a) := by
  have canon : canonical (demo m) m := by rw [canonical,demo,pairFst_pair]
  have choose (a : W) (v : vertex (demo m) a) : edge (demo m) a (stem a) := by
    have length := address_length v
    rw [demo,pairSnd_pair,List.length_replicate] at length
    have pos : SAT.ThreeSAT.Witness (taut m).encode (stem a) := by
      refine ⟨⟨_,rfl,?_,rfl⟩,(SAT.ThreeSAT.Syntax.encode_mem_language_iff _).mpr ?_⟩
      · simp only [taut,stem,List.length_append,PanelFormula.length_candidate,
          SAT.CNF.length_encode,SAT.Clause.length_encode,List.foldr_cons,List.foldr_nil,
          SAT.Lit.encodeRaw_length,SAT.Lit.pos,SAT.Lit.negVar]
        omega
      · intro c h
        rw [List.mem_singleton.mp h];rfl
    refine ⟨v,?_,List.prefix_rfl⟩
    rw [demo,pairFst_pair]
    exact pos
  refine ⟨canon,?_,choose⟩
  rintro ⟨a,v,miss⟩
  exact miss ⟨_,choose a v⟩

theorem cheap_and_many :
    (fun z => stem (pairSnd z)) ∈ FP ∧
      ∀ m b : ℕ, (∃ (f : Witness m → Witness b) (d : Witness b → W),
        ∀ a, edge (demo m) (List.ofFn a) (d (f a))) ↔ m ≤ b := by
  refine ⟨Cobham.appendFn_mem_FP (constFn_mem_FP _) pairSnd_mem_FP,fun m b => ?_⟩
  rw [code_size (demonstration m).1 (demonstration m).2.1,
    show Fintype.card (Witness b) = 2^b by simp [Witness]]
  exact Nat.pow_le_pow_iff_right (by decide)

end
end BarrierRoundTrip.Stars
#print axioms BarrierRoundTrip.Stars.apart
#print axioms BarrierRoundTrip.Stars.one_play
#print axioms BarrierRoundTrip.Stars.capacity
#print axioms BarrierRoundTrip.Stars.code_size
#print axioms BarrierRoundTrip.Stars.cheap_and_many

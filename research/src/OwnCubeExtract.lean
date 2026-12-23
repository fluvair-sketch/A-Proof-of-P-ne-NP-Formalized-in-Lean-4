import OwnCubeKernel
import OwnCubeActual
import OwnCubePivot
import OwnCubeRings

/-! At exact capacity a dialogue that distinguishes all the old
codes names the same row at the center as at a particular old code.
Build the K15 panel around that actual index. One further raw read
can change the reported column, with no change to the domain, code
budget, packet, or the eight candidates of the extracted panel. -/
namespace CoastlineQ.Own.Cube.Fold
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open PNP.Replay
open Port FinalWeave.Cube FinalWeave.Kernel
open Weave.OddCube Weave.Cauchy
open scoped Classical
noncomputable section

variable {E r h : ℕ} {y : W} (b : Board E) {A R : W → W} {T : Finset W}

theorem around (wide : 3≤E) (i : Slot E) :
    ∃ e : Corner ↪ Slot E, e Weave.OddCube.origin=i := by
  have size : Fintype.card Corner≤Fintype.card (Slot E) := by
    have small : Fintype.card Corner=2^3 := by simp [Corner,Fintype.card_prod,Fintype.card_bool]
    rw [small,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) wide
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  exact ⟨e.trans (Equiv.swap (e Weave.OddCube.origin) i).toEmbedding,Equiv.swap_apply_left _ _⟩

def SameRows (R : W → W) (e : Corner ↪ Slot E) (k : Corner) (T : Finset W) :=
  (∀ i, (replace b e k i).length≤b.page.length^3) ∧
  (∀ i, b.row (e i)∈T) ∧
  (∀ i, defend R b.page (replace b e k i)∈T)

theorem on_core (side : Middle b y) (core : Core b.page T) (audit : Crossing.contest R)
    (e : Corner ↪ Slot E) (k : Corner) : SameRows b R e k T := by
  refine ⟨?_,fun i => inside b core _,?_⟩
  · intro i
    unfold replace
    split
    · exact side.base.short
    exact b.short _
  intro i
  rw [measured b e k side audit]
  split
  · exact (compulsory side.extra).2 _ core
  exact inside b core _

structure Extraction (R : W → W) (p : Dialogue Bool r h)
    (e : Corner ↪ Slot E) (k : Corner) : Prop where
  same : p.call b.base=b.row (e k)
  bitAt : (b.codes (e k)).encode[b.site (e k)]?=some false ∧ b.base[b.site (e k)]?=some true
  oldOne : SecondExchange.total K15Code.f (stored b e)=1
  owner : output b e k (defend R b.page)=stored b e
  atOld : output b e k p.call=frozen b e k
  changed : output b e k p.call = overlay (stored b e) (pulse (k,k))
  failure : SecondExchange.total K15Code.f (output b e k p.call)≠1
  missing : p.call b.base≠defend R b.page b.base
  corrected : ∃ q : Dialogue Bool (r+1) h, Joint b Finset.univ R q ∧
    (∀ Q φ, Port.Legal Q φ q ↔ Port.Legal Q φ p) ∧
    output b e k q.call=stored b e
  common : ∀ T, Core b.page T → SameRows b R e k T
  encoded : ∀ {w : ℕ} {a d : W → W} (u : Feedback.Native.Ring w a d) (g : Fin w → Bool),
    trace (stored b e) (fun _ => (k,k)) (signAt u g) u.n = output b e k p.call

theorem extract (wide : 3≤E) (side : Middle b y) (audit : Crossing.contest R)
    (p : Dialogue Bool r h) (ok : Fits b Finset.univ p) (full : 2^E=2^h*(r+1)) :
    ∃ e : Corner ↪ Slot E, Extraction b R p e Weave.OddCube.origin := by
  have cap : 2^h*(r+1)≤(Finset.univ : Finset (Slot E)).card := by
    rw [Finset.card_univ,Fintype.card_fin,full]
  obtain ⟨i,_,eq⟩ := hits b Finset.univ p ok cap
  obtain ⟨e,loc⟩ := around wide i
  let k := Weave.OddCube.origin
  have same : p.call b.base=b.row (e k) := eq.trans (congrArg b.row loc.symm)
  have frozenTable := blind b e k ok same
  have diff := b.single (e k)
  obtain ⟨q,extra,legal⟩ := one_more b Finset.univ audit p ok
  refine ⟨e,same,⟨diff.2.1,diff.2.2.1⟩,initial b e,fresh b e k side audit,frozenTable,
    frozenTable.trans (toggle_one b e k side.base),?_,?_,
    ⟨q,extra,legal,corrected b e k side audit extra⟩,
    fun _ core => on_core b side core audit e k,?_⟩
  · rw [frozenTable]
    exact loses b e k side.base
  · rw [same,forced_answer b.valid audit side.extra]
    exact side.outside _
  intro w a d cycle g
  exact (ring_trace b e k side.base cycle g).trans frozenTable.symm

theorem detected {p : Dialogue Bool r h} {e : Corner ↪ Slot E} {k : Corner}
    (h : Extraction b R p e k) {w : ℕ} {a d : W → W} (cycle : Feedback.Native.Ring w a d)
    (g : Fin w → Bool) : SecondExchange.total K15Code.f (output b e k p.call)≠1 := by
  rw [←h.encoded cycle g]
  exact detects cycle h.oldOne _ _

end
end CoastlineQ.Own.Cube.Fold
#print axioms CoastlineQ.Own.Cube.Fold.extract
#print axioms CoastlineQ.Own.Cube.Fold.detected

import ReverseSignature

/-!
# The graph of a proposed reader

A query contributes edges at its signature, not at a separate vertex for
its representative. Only the choice of child uses the proposed decoder.
-/

namespace ReaderGraph

open SolverImage
open PNP.Transfer (Reader Correct)
open PNP.PrefixLanguage (Word Live)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)

inductive Node where
  | bot
  | top
  | sig (s : List Nat)

def atQ (r : Reader) (x p : Word) := Node.sig (key r.level x p)

def child (r : Reader) (x p : Word) : Word :=
  if r.answers x (p ++ [false]) then p ++ [false] else p ++ [true]

/-- Edges are presented in one direction; `Path` allows either direction. -/
inductive Edge (r : Reader) : Node → Node → Prop where
  | top {x p : Word} (h : Live x p) : Edge r (atQ r x p) Node.top
  | bot {x p : Word} (hw : ¬ Witness x p) (cap : x.length + 1 ≤ p.length) :
      Edge r (atQ r x p) Node.bot
  | step {x p : Word} (hw : ¬ Witness x p) (room : p.length < x.length + 1) :
      Edge r (atQ r x p) (atQ r x (child r x p))

def Path (r : Reader) := Relation.EqvGen (Edge r)

def Blocked (r : Reader) := Path r Node.bot Node.top

/-- Only the anchors and signatures realized by actual queries are legal. -/
def Legal (r : Reader) : Node → Prop
  | .bot => True
  | .top => True
  | .sig s => ∃ x p : Word, key r.level x p = s

theorem atQ_legal (r : Reader) (x p : Word) : Legal r (atQ r x p) :=
  ⟨x, p, rfl⟩

theorem edge_legal {r : Reader} {u v : Node} (e : Edge r u v) : Legal r u ∧ Legal r v := by
  cases e with
  | top _ => exact ⟨atQ_legal r _ _, True.intro⟩
  | bot _ _ => exact ⟨atQ_legal r _ _, True.intro⟩
  | step _ _ => exact ⟨atQ_legal r _ _, atQ_legal r _ _⟩

theorem live_top (r : Reader) {x p : Word} (h : Live x p) : Path r (atQ r x p) Node.top :=
  Relation.EqvGen.rel _ _ (Edge.top h)

private theorem child_data (r : Reader) (x p : Word) :
    p <+: child r x p ∧ (child r x p).length = p.length + 1 := by
  unfold child
  split
  · exact ⟨List.prefix_append p [false], by simp⟩
  · exact ⟨List.prefix_append p [true], by simp⟩

private theorem parent_live {r : Reader} {x p : Word} (h : Live x (child r x p)) : Live x p := by
  obtain ⟨w, hw, pre⟩ := h
  exact ⟨w, hw, (child_data r x p).1.trans pre⟩

/-- Below a dead prefix either prediction stays dead and consumes one bit. -/
theorem dead_bot (r : Reader) {x p : Word} (h : ¬ Live x p) : Path r (atQ r x p) Node.bot := by
  have notWitness {q : Word} (dead : ¬ Live x q) : ¬ Witness x q :=
    fun hw => dead ⟨q, hw, List.prefix_refl q⟩
  generalize eq : x.length + 1 - p.length = n
  induction n generalizing p with
  | zero =>
    have cap : x.length + 1 ≤ p.length := by omega
    exact Relation.EqvGen.rel _ _ (Edge.bot (notWitness h) cap)
  | succ n ih =>
    have room : p.length < x.length + 1 := by omega
    have dead : ¬ Live x (child r x p) := fun hc => h (parent_live hc)
    have len : x.length + 1 - (child r x p).length = n := by
      rw [(child_data r x p).2]
      omega
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Edge.step (notWitness h) room)) (ih (p := child r x p) dead len)

/-- Extend the original table to the two anchors. -/
private def lit (r : Reader) : Node → Prop
  | .bot => False
  | .top => True
  | .sig s => r.decode s = true

private theorem edge_lit {r : Reader} (hr : Correct r) {u v : Node} (e : Edge r u v) :
    lit r u ↔ lit r v := by
  cases e with
  | @top x p h =>
    change r.answers x p = true ↔ True
    exact ⟨fun _ => True.intro, fun _ => (hr x p).mpr h⟩
  | @bot x p bad cap =>
    change r.answers x p = true ↔ False
    rw [hr x p]
    refine ⟨?_, False.elim⟩
    rintro ⟨w, hw, pre⟩
    have same : p = w := common_prefix pre (List.prefix_refl w)
      (Nat.le_antisymm pre.length_le ((witness_length_le x w hw).trans cap))
    subst w
    exact bad hw
  | @step x p _ room =>
    change r.answers x p = true ↔ r.answers x (child r x p) = true
    rw [hr x p, hr x (child r x p)]
    refine ⟨?_, fun hc => parent_live hc⟩
    intro hp
    unfold child
    split
    · rename_i yes
      exact (hr _ _).mp yes
    · rename_i no
      exact (children hp room).resolve_left fun hl => no ((hr _ _).mpr hl)

private theorem path_lit {r : Reader} (hr : Correct r) {u v : Node} (path : Path r u v) :
    lit r u ↔ lit r v := by
  unfold Path at path
  induction path with
  | rel _ _ e => exact edge_lit hr e
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem no_path {r : Reader} (hr : Correct r) : ¬ Blocked r := by
  intro h
  have same : lit r Node.bot ↔ lit r Node.top := path_lit hr h
  exact same.mpr True.intro

/-- The new table reads membership in the original graph's top component.
It need not agree with the proposed table. -/
theorem repair {r : Reader} (h : ¬ Blocked r) : ∃ t : Reader, t.level = r.level ∧ Correct t := by
  classical
  let t : Reader := ⟨r.level, fun s => decide (Path r (Node.sig s) Node.top)⟩
  refine ⟨t, rfl, ?_⟩
  intro x p
  change decide (Path r (atQ r x p) Node.top) = true ↔ Live x p
  rw [decide_eq_true_eq]
  refine ⟨?_, live_top r⟩
  intro toTop
  by_contra dead
  exact h (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (dead_bot r dead)) toTop)

/-- Universality over proposed tables is essential: disconnection repairs
one table, whereas a path only rules out its own defining table. -/
theorem path_iff_r1 : (∀ r : Reader, Blocked r) ↔ PNP.ArithmeticTransfer.SourceTransfer := by
  rw [PNP.ArithmeticTransfer.source_iff_no_supply, PNP.Weaving.supply_iff_reader]
  constructor
  · rintro paths ⟨r, hr⟩
    exact no_path hr (paths r)
  · intro none r
    by_contra h
    obtain ⟨t, _, ht⟩ := repair h
    exact none ⟨t, ht⟩

end ReaderGraph

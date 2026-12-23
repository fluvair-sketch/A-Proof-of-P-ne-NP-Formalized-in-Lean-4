import PositiveTest

/-! # Transporting both children by witness maps

The two maps need not be inverses. In particular, appending tautologies can
increase the witness bound, so the return map may have to discard a suffix.
-/
namespace TransportCert
open PNP LivePairs LiveFork

def Accept (q : Query) (u w : List Bool) :=
  Complexity.SAT.ThreeSAT.Witness q.1 w ∧ q.2 ++ u <+: w

structure Bridge (q y : Query) where
  up : List Bool → List Bool → List Bool
  down : List Bool → List Bool → List Bool
  forward : ∀ b : Bool, ∀ w, Accept q [b] w → Accept y [b] (up [b] w)
  backward : ∀ b : Bool, ∀ w, Accept y [b] w → Accept q [b] (down [b] w)
  unfinished : ¬ Complexity.SAT.ThreeSAT.Witness y.1 y.2

theorem Bridge.live {q y : Query} (T : Bridge q y) (b : Bool) :
    yes (child y b) ↔ yes (child q b) := by
  change (∃ w, Accept y [b] w) ↔ ∃ w, Accept q [b] w
  constructor
  · rintro ⟨w, h⟩
    exact ⟨_, T.backward b w h⟩
  · rintro ⟨w, h⟩
    exact ⟨_, T.forward b w h⟩

theorem Bridge.forced {q y : Query} (T : Bridge q y) {b : Bool} (h : Forced q b) :
    Forced y b :=
  ⟨T.unfinished, fun i => (T.live i).trans (h.2 i)⟩

/-- Transport first along `T`, then along `U`, returning in reverse order. -/
def Bridge.comp {q y z : Query} (T : Bridge q y) (U : Bridge y z) : Bridge q z where
  up u w := U.up u (T.up u w)
  down u w := T.down u (U.down u w)
  forward b w h := U.forward b _ (T.forward b w h)
  backward b w h := T.backward b _ (U.backward b w h)
  unfinished := U.unfinished

/-- The state refers to the two children, not to acceptance of the prefix itself. -/
inductive State where
  | Reject | Left | Right | Tie

def HasState (q : Query) : State → Prop
  | .Reject => ¬ yes (child q false) ∧ ¬ yes (child q true)
  | .Left => yes (child q false) ∧ ¬ yes (child q true)
  | .Right => ¬ yes (child q false) ∧ yes (child q true)
  | .Tie => yes (child q false) ∧ yes (child q true)

theorem unique_state (q : Query) : ∃! s, HasState q s := by
  have ex : ∃ s, HasState q s := by
    by_cases l : yes (child q false) <;> by_cases r : yes (child q true)
    · exact ⟨.Tie, l, r⟩
    · exact ⟨.Left, l, r⟩
    · exact ⟨.Right, l, r⟩
    · exact ⟨.Reject, l, r⟩
  obtain ⟨s, hs⟩ := ex
  refine ⟨s, hs, ?_⟩
  intro t ht
  cases s <;> cases t <;> rcases hs with ⟨a, b⟩ <;> rcases ht with ⟨c, d⟩ <;>
    first | rfl | contradiction

/-- No forced-bit assumption is needed, including for rejection and ties. -/
theorem Bridge.state {q y : Query} (T : Bridge q y) (s : State) :
    HasState y s ↔ HasState q s := by
  cases s <;> simp only [HasState, T.live]

open Complexity.SAT

/-- Separate the syntax, length and evaluation checks on an actual encoding. -/
theorem witness_encode_iff (f : CNF) (w : List Bool) :
    ThreeSAT.Witness f.encode w ↔
      f.Is3CNF ∧ w.length ≤ f.encode.length + 1 ∧ CNF.eval w f = true := by
  constructor
  · rintro ⟨⟨g, he, len, ev⟩, hs⟩
    have eq : f = g := CNF.encode_injective he
    subst g
    exact ⟨(ThreeSAT.Syntax.encode_mem_language_iff f).mp hs, len, ev⟩
  · rintro ⟨hf, len, ev⟩
    exact ⟨⟨f, rfl, len, ev⟩, (ThreeSAT.Syntax.encode_mem_language_iff f).mpr hf⟩

/-- Unary variable indices put every lookup strictly below the old cap. -/
theorem eval_take_cap (f : CNF) (w : List Bool) :
    CNF.eval (w.take (f.encode.length + 1)) f = CNF.eval w f :=
  CNF.eval_take w f _ (Nat.lt_succ_of_le (CNF.maxVar_le_encode_length f))

theorem take_witness {f : CNF} (hf : f.Is3CNF) {w : List Bool}
    (ev : CNF.eval w f = true) :
    ThreeSAT.Witness f.encode (w.take (f.encode.length + 1)) :=
  (witness_encode_iff f _).mpr
    ⟨hf, List.length_take_le _ _, (eval_take_cap f w).trans ev⟩

/-- Forward transport preserves the entire word, even when it is short. -/
theorem padding_witness {f g : CNF} (hg : g.Is3CNF) (taut : ∀ w, CNF.eval w g = true)
    {w : List Bool} (hw : ThreeSAT.Witness f.encode w) :
    ThreeSAT.Witness (CNF.encode (f ++ g)) w := by
  obtain ⟨hf, len, ev⟩ := (witness_encode_iff f w).mp hw
  refine (witness_encode_iff (f ++ g) w).mpr ⟨?_, ?_, ?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (hf c) (hg c)
  · rw [CNF.encode_append, List.length_append]
    omega
  · rw [CNF.eval_append, ev, taut w, Bool.and_true]

/-- Returning only needs the original conjuncts, not tautologicity of the rest. -/
theorem truncate_witness {f g : CNF} (hf : f.Is3CNF) {w : List Bool}
    (hw : ThreeSAT.Witness (CNF.encode (f ++ g)) w) :
    ThreeSAT.Witness f.encode (w.take (f.encode.length + 1)) := by
  have ev := ((witness_encode_iff (f ++ g) w).mp hw).2.2
  rw [CNF.eval_append, Bool.and_eq_true] at ev
  exact take_witness hf ev.1

/-- Append any certified block of tautological triples without changing the
prefix. Neither map consults a satisfiability answer or chooses a witness. -/
def padding {f g : CNF} (hf : f.Is3CNF) (hg : g.Is3CNF) (taut : ∀ w, CNF.eval w g = true)
    {p : List Bool} (short : p.length ≤ f.encode.length + 1)
    (unfinished : ¬ ThreeSAT.Witness f.encode p) :
    Bridge (f.encode, p) (CNF.encode (f ++ g), p) where
  up _ w := w
  down _ w := w.take (f.encode.length + 1)
  forward _ _ h := ⟨padding_witness (f := f) hg taut h.1, h.2⟩
  backward b w h := by
    have hw := truncate_witness (g := g) (w := w) hf h.1
    refine ⟨hw, ?_⟩
    have hp : p ++ [b] <+: w := h.2
    -- At equality, truncation would make the old prefix itself a witness.
    have room : p.length < f.encode.length + 1 := by
      apply lt_of_le_of_ne short
      intro eq
      have e := List.prefix_iff_eq_take.mp ((List.prefix_append p [b]).trans hp)
      rw [eq] at e
      exact unfinished (e.symm ▸ hw)
    have fit : (p ++ [b]).length ≤ f.encode.length + 1 := by
      rw [List.length_append]
      exact room
    change p ++ [b] <+: w.take (f.encode.length + 1)
    rw [List.prefix_iff_eq_take, List.take_take, min_eq_left fit]
    exact List.prefix_iff_eq_take.mp hp
  unfinished h := by
    have hw := truncate_witness (g := g) (w := p) hf h
    rw [List.take_of_length_le short] at hw
    exact unfinished hw

/-- Single-clause interface; for example use `rfl` and `complementary i l`. -/
def padding_clause {f : CNF} (hf : f.Is3CNF) {c : Clause} (width : c.length = 3)
    (taut : ∀ w, Clause.eval w c = true) {p : List Bool}
    (short : p.length ≤ f.encode.length + 1) (unfinished : ¬ ThreeSAT.Witness f.encode p) :
    Bridge (f.encode, p) (CNF.encode (f ++ [c]), p) :=
  padding (g := [c]) hf (by simp [width])
    (fun w => by rw [CNF.eval_cons, taut w, CNF.eval_nil, Bool.and_true]) short unfinished

theorem complementary (i : Nat) (l : Lit) (w : List Bool) :
    Clause.eval w [⟨true, i⟩, ⟨false, i⟩, l] = true := by
  cases h : Assignment.get w i <;> simp [Clause.eval, Lit.eval, h]

/-- Forced parents already supply the original syntax and length bound. -/
theorem padding_forced {f g : CNF} (hg : g.Is3CNF) (taut : ∀ w, CNF.eval w g = true)
    {p : List Bool} {b : Bool} (h : Forced (f.encode, p) b) :
    Forced (CNF.encode (f ++ g), p) b := by
  obtain ⟨w, hw, hp⟩ := LiveFork.positive h
  have hf := (ThreeSAT.Syntax.encode_mem_language_iff f).mp hw.2
  have short : p.length ≤ f.encode.length + 1 :=
    hp.length_le.trans (ThreeSAT.witness_length_le _ _ hw)
  exact (padding hf hg taut short h.1).forced h

/-- A caller with a forced query need not decode its formula first. -/
theorem padding_query {g : CNF} (hg : g.Is3CNF) (taut : ∀ w, CNF.eval w g = true)
    {q : Query} {b : Bool} (h : Forced q b) : Forced (q.1 ++ g.encode, q.2) b := by
  obtain ⟨x, p⟩ := q
  obtain ⟨w, hw, _⟩ := LiveFork.positive h
  obtain ⟨f, he, _⟩ := hw.1
  change x = f.encode at he
  subst x
  change Forced (f.encode ++ g.encode, p) b
  rw [← CNF.encode_append]
  exact padding_forced hg taut h

/-- The same encoded suffix works simultaneously for every selected parent.
The original witness still binds all marks on its path. -/
theorem padding_all {ι : Type*} {g : CNF} (hg : g.Is3CNF) (taut : ∀ w, CNF.eval w g = true)
    {x w : List Bool} (hw : ThreeSAT.Witness x w) {p : ι → List Bool} {b : ι → Bool}
    (selected : ∀ i, Forced (x, p i) (b i)) :
    ThreeSAT.Witness (x ++ g.encode) w ∧
      ∀ i, Forced (x ++ g.encode, p i) (b i) ∧ (p i <+: w → p i ++ [b i] <+: w) := by
  obtain ⟨f, he, _⟩ := hw.1
  subst x
  rw [← CNF.encode_append]
  have kept := padding_witness hg taut hw
  refine ⟨kept, ?_⟩
  intro i
  have hi := padding_forced hg taut (selected i)
  exact ⟨hi, LiveFork.all_extensions hi w kept⟩

end TransportCert

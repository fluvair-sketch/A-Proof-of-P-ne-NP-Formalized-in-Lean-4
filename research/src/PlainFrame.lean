import PlainEvery

/-! Every prefix along the single word can be inspected in a frame of
the same length. The formula and the prefix are recoverable in FP.
Physical depths still differ. No padding changes the 3-CNF or the path. -/
namespace BarrierRoundTrip.Plain.Trace
open Complexity
open Stars (W edge live)
open Shores (SAT3 repeated)
open Thread (Built)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def frame (z : W) :=
  let x := pairFst z
  let p := pairSnd z
  pair x (pair p (List.replicate (2*(x.length+1-p.length)) false))
def unpack (z : W) := pair (pairFst z) (pairFst (pairSnd z))
def look (F : W → W) (k : ℕ) (x p : W) := signature k (F (pair x p))

theorem frame_fp : frame ∈ FP := by
  have width := (UnaryFn.const 2).mul
    (((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).sub (UnaryFn.length pairSnd_mem_FP))
  exact mem_FP_pair pairFst_mem_FP (mem_FP_pair pairSnd_mem_FP (width.replicate_mem_FP false))

theorem unpack_fp : unpack ∈ FP :=
  mem_FP_pair pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)

theorem recover (x p : W) : unpack (frame (pair x p))=pair x p := by
  simp only [unpack,frame,pairFst_pair,pairSnd_pair]

theorem width {x p w : W} (valid : SAT.ThreeSAT.Witness x w) (h : p <+: w) :
    (frame (pair x p)).length = 4*x.length+6 := by
  have le := h.length_le.trans (SAT.ThreeSAT.witness_length_le _ _ valid)
  simp only [frame,pairFst_pair,pairSnd_pair,pair_length,List.length_replicate]
  omega

theorem preserve {r t : W → List ℕ} (e : ∀ u v, r u=r v → t u=t v)
    {p w : W} {n : ℕ} (h : chain r p w n) : chain t p w n := by
  induction n generalizing p with
  | zero => exact (show p <+: w from h)
  | succ n ih =>
    obtain ⟨u,v,b,d,next⟩ := h
    exact ⟨u,v,b,⟨d.1,d.2.1,d.2.2.1,e _ _ d.2.2.2⟩,ih next⟩

def blocked (g F : W → W) (k n : ℕ) :=
  ∃ x ∈ SAT3, live (g x) (repeated x false) ∧
    ∀ w, edge (g x) (repeated x false) w →
      chain (look F k (pairFst (g x))) (start x) w n

theorem after_fp {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) (ne : P ≠ NP)
    {F : W → W} (hF : F ∈ FP) (k n : ℕ) : blocked g F k n := by
  obtain ⟨m,read⟩ := FixedTests.modulus hF k
  obtain ⟨x,sat,liveAt,all⟩ := forced fp ok ne m n
  exact ⟨x,sat,liveAt,fun w e => preserve (fun u v => read _ _) (all w e)⟩

theorem reflect {g F G : W → W} (fast : G ∈ FP)
    (inverse : ∀ x p, G (F (pair x p))=pair x p) (all : ∀ k, blocked g F k 1)
    (k : ℕ) : obstruction g k 1 := by
  obtain ⟨m,read⟩ := FixedTests.modulus fast k
  obtain ⟨x,sat,liveAt,each⟩ := all m
  refine ⟨x,sat,liveAt,fun w e => preserve ?_ (each w e)⟩
  intro u v agree
  have hit := read (F (pair (pairFst (g x)) u)) (F (pair (pairFst (g x)) v)) agree
  rw [inverse,inverse] at hit
  exact hit

theorem equal_width {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    ((∀ k n, blocked g frame k n) ↔ P ≠ NP) ∧
    ((∀ k, blocked g frame k 1) ↔ P ≠ NP) := by
  have one : (∀ k, blocked g frame k 1) → P ≠ NP :=
    fun h => (equivalence fp ok).2.mp (reflect unpack_fp recover h)
  exact ⟨⟨fun h => one (fun k => h k 1),fun ne => after_fp fp ok ne frame_fp⟩,
    ⟨one,fun ne k => after_fp fp ok ne frame_fp k 1⟩⟩

/-- The missing address and the live test address are different, on
one and the same public formula. All conflicts are internal to that
fixed live ticket's continuations, not to the empty fibre. -/
theorem same_board {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x))
    (ne : P ≠ NP) (k n : ℕ) :
    ∃ x ∈ SAT3, ∃ h, spare (g x) h ∧ h≠repeated x false ∧
      live (g x) (repeated x false) ∧
      ∀ w, edge (g x) (repeated x false) w →
        (∀ i, routed (g x) (repeated x false) i i w) ∧
        (∀ p : W, p <+: w → (frame (pair (pairFst (g x)) p)).length =
          4*(pairFst (g x)).length+6) ∧
        chain (look frame k (pairFst (g x))) (start x) w n := by
  obtain ⟨x,sat,atZero,each⟩ := after_fp fp ok ne frame_fp k n
  obtain ⟨h,u,_⟩ := Thread.unique (ok x)
  refine ⟨x,sat,h,(spare_iff (ok x).1 _).mpr u,?_,atZero,fun w e => ?_⟩
  · exact fun eq => u.2 (eq.symm ▸ atZero)
  · exact ⟨fun i => (literal (ok x).1 _ _ _ _).mpr ⟨rfl,e⟩,
      fun _ p => width e.2.1 p,each w e⟩

end
end BarrierRoundTrip.Plain.Trace
#print axioms BarrierRoundTrip.Plain.Trace.width
#print axioms BarrierRoundTrip.Plain.Trace.after_fp
#print axioms BarrierRoundTrip.Plain.Trace.equal_width
#print axioms BarrierRoundTrip.Plain.Trace.same_board

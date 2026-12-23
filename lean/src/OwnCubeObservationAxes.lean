import OwnCubeObservationSignal

/-! Enlarging the required set and refining the reader's information
are two different changes. The first restricts the choices. The second
can allow different choices on previously indistinguishable inputs. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity
open KnotRoundTrip.Next Feedback.Native
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section

variable {j E l n : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} {s : Record q A l b} {e : Corner ↪ Slot E} {f : Rule s.Early}
    {T : Finset W} {X Y Z : Type}

theorem less_required {U V : X → Finset W} {view : X → Y}
    (sub : ∀ x, U x⊆V x) (can : Decodes s e f V view) : Decodes s e f U view := by
  obtain ⟨g,h⟩ := can
  exact ⟨g,fun x => smaller s e f (sub x) (h x)⟩

theorem more_information (h : Boundary s e f n T) {test : X → Finset W}
    (sub : ∀ x, test x⊆unseen b e T) {old : X → Y} {new : X → Z}
    (refine : ∀ x y, new x=new y → old x = old y)
    (can : Decodes s e f test old) : Decodes s e f test new := by
  apply (factor h test sub new).mpr
  intro x
  obtain ⟨r,mem,absent⟩ := (factor h test sub old).mp can x
  exact ⟨r,mem,fun z same => absent z (refine z x same)⟩

theorem collision (h : Boundary s e f n T) (view : ↥(unseen b e T) → Y)
    {x y : ↥(unseen b e T)} (ne : x≠y) (same : view x=view y) :
    ¬Decodes s e f (facet (unseen b e T)) view :=
  fun ok => ne ((exactly_separate h view).mp ok same)

theorem limited (h : Boundary s e f n T) (many : 2≤(unseen b e T).card) :
    ¬Decodes s e f (facet (unseen b e T)) (fun _ => ()) := by
  intro possible
  have inj := (exactly_separate h _).mp possible
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_unit] at card
  omega

variable {a : Supply} {u K : ℕ} {G : W → W} {x : Qualified m.A}
    {b : Board (3*u)} {y : W} {s : Record q m.A x.val b}
    {e : Corner ↪ Slot (3*u)} {d : Dialogue Bool (2^(3*u)-1) 0}

/-- Counting available observations of the omitted row, not
counting time steps. The same rule and history work at all k. -/
theorem main (g : Aligned a m q G K u x b y n T s e d)
    (big : 4096≤(Shore.page m.A x.val).length) :
    let H := unseen b e T
    ∃ f : Rule s.Early,
      Reliable (Select.packet m.A x.val) (Shore.page m.A x.val).length f ∧
      Solves (Select.packet m.A x.val) T f s.earlier ∧
      Boundary s e f n T ∧ UpTo s e f T (H.card-1) ∧
      Decodes s e f (facet H) (facet H) ∧
      ¬Decodes s e f (facet H) (fun _ => ()) ∧
      (∀ k, (∃ view : ↥H → Fin k → Bool, Decodes s e f (facet H) view) ↔ n-8≤2^k) ∧
      (2≤u → ∀ k, ∀ view : ↥H → Fin k → Bool, Decodes s e f (facet H) view → 3*u≤k) := by
  obtain ⟨size,many,_,f,law,early,limits,less,_⟩ := aligned g big
  refine ⟨f,law,early,limits,less,visible_input limits,limited limits many,?_,?_⟩
  · intro k
    have eq : n-8=(unseen b e T).card := by omega
    rw [eq]
    exact bit_bound limits k
  intro large k view valid
  have cap := (bit_bound limits k).mp ⟨view,valid⟩
  obtain ⟨lower,upper⟩ := g.stage.entries
  by_contra! small
  have exp : 2^k*2≤2^(3*u) := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) small
  have high : 2^4≤2^(3*u) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.less_required
#print axioms CoastlineQ.Own.Cube.Observation.more_information
#print axioms CoastlineQ.Own.Cube.Observation.main

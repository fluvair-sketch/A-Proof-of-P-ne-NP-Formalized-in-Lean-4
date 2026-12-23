import OwnCubeOneEscape

/-! One set of recorded circuits and checks, with the latest
physical return at the designated corner. The changing plate and the
old observer's table are literally equal at the indicated threshold.
This theorem assumes the original supply and does not infer the
missing simultaneous success. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity
open KnotRoundTrip.Next Feedback.Native
open Saturation hiding W
open FinalWeave.Cube (Core)
open PNP.Weaving (Supply)
open Port PNP.Replay Bundle Context
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

variable {m : Machines} {q : Process m} {a : Supply}
    {G : W → W} {K u n : ℕ} {x : Qualified m.A}
    {b : Board (3*u)} {y : W} {T : Finset W}
    {s : Record q m.A x.val b}
    {e : Corner ↪ Slot (3*u)} {d : Dialogue Bool (2^(3*u)-1) 0}

local notation "o" => Weave.OddCube.origin

def Constraints (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u)) (T : Finset W)
    (y : W) (n : ℕ) (ρ : Polynomial ℕ) :=
  let p := Shore.page m.A x.val
  let P := Select.packet m.A x.val
  ∀ f : Rule s.Early, Reliable P p.length f →
    let ok := SecondExchange.total K15Code.f (result s e f)=1
    (ok ↔ result s e f = original s e) ∧
    (ok ↔ SameWord p ρ P f s.finalCode) ∧
    (ok ↔ ∃ C, OnList s e f T C) ∧
    (∀ S, Recover s e f S ↔ ok ∨ Hits p S) ∧
    (∀ k, Tolerates s e f T k ↔ ok ∨ 0<k) ∧
    Replays s e f {y} (route s e f b.base) ∧ GridFits s e f (route s e f b.base) ∧
    (Solves P T f s.earlier → ¬ok) ∧
    (ok → ∃ i : s.Early, b.row i∈T ∧ ¬Pinned.GoodAt P (mix P f s.earlier) (b.row i)) ∧
    (¬ok → Ends s e f T n ∧
      (∀ S, Recover s e f S ↔ Hits p (entire p S)) ∧
      (∀ z, Recover s e f {z} ↔ z∈forcedSet p) ∧
      ∀ L, GridFits s e f L → (L o).length≤p.length^3 →
        ∃ z∈T, (∀ j, z≠b.row (e j)) ∧ ¬demand p (L o) z)

structure Aligned (a : Supply) (m : Machines) (q : Process m) (G : W → W) (K u : ℕ)
    (x : Qualified m.A) (b : Board (3*u)) (y : W) (n : ℕ) (T : Finset W)
    (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u)) (d : Dialogue Bool (2^(3*u)-1) 0) : Prop where
  stage : Weave.Stage a m q G K u x b y n T s
  latest : e o=s.last
  solves : b.solves m.reader.answers d
  balance : b.Balanced Finset.univ d
  joint : Meeting m b y d e
  initial : original s e=Fold.stored b e
  exact : ∀ ρ : Polynomial ℕ, Drop.Contract ρ →
    Weave.Frontier m G q x b s ρ ∧ Constraints (x:=x) s e T y n ρ ∧
    ∀ i : s.Early, Coincidence (x:=x) s e d ρ G i
  names : let p := Shore.page m.A x.val
          let D := Head.names m.A x.val
          Minimal p D ∧ 2^(5*(2*p.length+3))≤D.card ∧ Disjoint D (forcedSet p) ∧
            ∀ U, Core p U → (U∩D).card=1

set_option maxHeartbeats 1000000 in
theorem on_stage (stage : Weave.Stage a m q G K u x b y n T s)
    (big : 4096≤(Shore.page m.A x.val).length)
    (latest : e o=s.last) {ρ : Polynomial ℕ} (contract : Drop.Contract ρ) :
    Constraints (x:=x) s e T y n ρ := by
  intro f law
  have real := x.property
  have core := stage.trail.final.core
  have side := stage.data.data.pivot
  have high := stage.entries.2
  rw [stage.packet] at high
  have replay := recenter s e f stage.packet side law core
  obtain ⟨read,same⟩ := exit_iff s e real big latest law contract
  have copies := read.trans same
  refine ⟨read,copies,(exact_core s e f real big latest law core).symm,
    fun _ => criterion s e f real big latest law,
    fun _ => amount s e f real big stage.packet side latest law core _,
    replay.2.2.1,replay.2.2.2.1,fun solve =>
      (no_joint s e f real big latest law core contract solve).1,
    fun ok => (stage.separate ρ contract f law).2.1 (copies.mp ok),fun missed => ?_⟩
  have activeSlot := active s e f big latest law missed
  rw [latest] at activeSlot
  refine ⟨last_face s e f stage.trail high big latest law missed,fun _ =>
    (escape_iff s e f real big latest law missed).1,
    (escape_iff s e f (S:=T) real big latest law missed).2,
    fun _ ok paid => elsewhere s e f latest activeSlot law core ok paid⟩

set_option maxHeartbeats 1300000 in
theorem synthesis (a : Supply) :
    ∃ (m : Machines) (q : Process m) (G : W → W) (K N : ℕ),
      Weave.Programs m G ∧ 0<K ∧ ∀ u≥N,
      ∃ (x : Qualified m.A) (b : Board (3*u)) (y : W) (n : ℕ)
        (T : Finset W) (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u))
        (d : Dialogue Bool (2^(3*u)-1) 0), Aligned a m q G K u x b y n T s e d := by
  obtain ⟨m,q,G,K,N,programs,pos,pages⟩ := Weave.endpoint a
  refine ⟨m,q,G,K,max N 131072,programs,pos,fun u high => ?_⟩
  obtain ⟨g,wide⟩ := max_le_iff.mp high
  obtain ⟨x,b,y,n,T,s,stage,all⟩ := pages u g
  have large : 131072≤(Shore.page m.A x.val).length := by
    rw [←stage.packet,stage.data.size]
    exact wide.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ m.pos))
  obtain ⟨d,e,solves,bal,test,last⟩ := align stage.data s
  have ref := priced_reference (G:=G) stage.reference.1.1.1
  obtain ⟨C,only⟩ := Head.real_test x.property large
  refine ⟨x,b,y,n,T,s,e,d,⟨stage,last,solves,bal,test,before s e,?_,
    names_or_one (C:=C) only stage.trail.final.core⟩⟩
  exact fun ρ h => ⟨all ρ h,on_stage stage (by omega) last h,
    match_at s e test last stage.data.data.pivot.base h ref⟩

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.on_stage
#print axioms CoastlineQ.Own.Cube.Plate.synthesis

import PivotFixed
import PivotMove

/-! The optimizer and public board are fixed before the time
horizon is specified. For every sufficiently late own packet, the
two excluded KEEP rows share a single explicit counterfactual input.
Both absolute induced boundaries are named. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Tickets (two)
open CoastlineQ.NativeJoin (prior_at heads_available Old heads letters)
open Verdict (pack rule)
open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactDomain_own fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k pad j t H : ℕ} {D : TM k} {P : Packet} {r y c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
variable {F : Verdict.Rule P.D.toTM} {b : Bool}
open CoastlineQ.NativeJoin (Loc)
open Finset
variable {U B E S T : Finset Bits} {z y₂ : Bool → Bits} {p : Bits}

def pairFacts (D : TM k) (pad H : ℕ) (U : Finset Bits) (r : Bits) :=
  let p := page D pad
  let B := prior U (order D pad) r
  let X := pack D pad
  ∃ t m a v, Triple X (rule D) H r t m a v ∧
    (∀ c, contender p U (order D pad) r c →
      ∃ C : RawCircuit, c=C.encode ∧ C.encode.length≤p.length^3 ∧ values X t m a v C) ∧
    ∃ (z y : Bool → Bits) (E S : Finset Bits), Linked p B E z ∧ Strip p B E z S ∧
      Coast.Native.limit p.length≤S.card+3 ∧ Function.Injective y ∧
      (∀ b, z b∈U ∧ y b∈E ∧ Twin X (rule D) H r t m v b (z b) (y b)) ∧
      ∃ W : Bool → Finset Bits, (∀ b, core p S E (z b) (W b) ∧
        Cut.forced_support D pad H (W b)) ∧ S⊆W false ∩ W true ∧ W false≠W true ∧
        W false \ W true ⊆ insert (z false) E ∧ W true \ W false ⊆ insert (z true) E

theorem paired_facts (h : real D pad) (s : 1024≤(page D pad).length)
    (w : Cut.Windows (pack D pad) (page D pad).length H)
    (l : rows (page D pad) U) (x : facts D pad H U r) : pairFacts D pad H U r := by
  obtain ⟨t,m,a,v,g⟩ := actual w.codec.fit x.2.1
  obtain ⟨z,y,E,f,u,k⟩ := pins h l x.1 g
  obtain ⟨S,q⟩ := thin f
  have closure : Cone.subset (page D pad) (prior U (order D pad) r) :=
    fun _ d => (l _).mp (mem_filter.mp d).1
  have v₀ := arbitrary h s
  choose W j using near f q v₀ s closure (fun b => (l _).mp (k b).1)
  refine ⟨t,m,a,v,g,fun _ => readout l x.1 g,z,y,E,S,f,q,large f q v₀,u,k,W,
    fun b => ⟨j b,?_⟩,separate_supports f q (j false) (j true)⟩
  exact Cut.support w (j b).1.rows (fun t => Cone.flat t _ (j b).2.2.2.2)


def full (D : TM k) (pad H : ℕ) (r c : Bits) (U : Finset Bits) :=
  response D pad r c ∧ contender (page D pad) U (order D pad) r c ∧
    facts D pad H U r ∧ pairFacts D pad H U r

theorem fill (h : real D pad) (s : 1024≤(page D pad).length)
    (w : Cut.Windows (pack D pad) (page D pad).length H)
    (j : response D pad r c) (v : rows (page D pad) U) : full D pad H r c U := by
  obtain ⟨q,d⟩ := contract
  have row := (event_iff d h r).mpr j.1
  have x := (reform d h v r).mp row
  have len := (v r).mp x.member
  have a : contender (page D pad) U (order D pad) r c :=
    (express (c:=c) (align h v len).1).mp j.2.1
  have f : faithful U (order D pad) :=
    coding (P:=pack D pad) (F:=rule D) (fun i y => (v i).mp y)
  obtain ⟨i,b,_⟩ := localized h s w v
  have u : i=r := unique x f b.1
  subst i
  exact ⟨j,a,b,paired_facts h s w v b⟩

end
end KnotRoundTrip.Next.Shore.Pivot




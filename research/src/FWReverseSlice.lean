import FWReverseNet
import FWReversePorts
import FWReverseBoundary

/-! Freeze the public gate before choosing an implementation of the
    terminal test. The unconditioned construction requires only a
    bounded table of tests. The conditional one has no circuit cap. -/
namespace FinalWeave.Reverse
open Complexity
open KnotRoundTrip.Next.Coast.Native (Bits)
open BarrierRoundTrip
open GateSelf OrthCore
open PNP.PrefixLanguage (Live)
open PNP.Transfer (Reader Correct)
open SelfRecognition (ask reserve Encodes)
open SolverImage (Back)
open Parity (liveRow rightBit signal cost event asField reversed single)
open scoped Classical
noncomputable section
variable {p r j z X : Bits} {A : List Bits} {g R S : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ} {C : Prog m}

open KnotRoundTrip.Next Coast.Native
open Feedback.Native (pack)
open Parity (Window joint board query reject)
open SolverImage (mask)
open PNP.Weaving (Supply)

def fixedLen (p : Bits) (A : List Bits) (r j z : Bits) :=
  (pack p (board A r j z false false)).length

theorem finite_programs (m : ℕ) : Finite (Prog m) := by
  let save (C : Prog m) := (C.trace,C.low,C.alpha)
  apply Finite.of_injective save
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simp only [save,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

/- All minimum implementations at this input length are covered by
    one public gate. Its behavior on longer arbitrary words is not
    assumed to be optimal. -/
set_option maxHeartbeats 1900000 in
theorem fixed_first (n m : ℕ) (built : ∀ x, Thread.Built x (g x)) (fp : R∈FP)
    (red : Parity.Reduction R) (lifted : ReversePrefix.Reduction S)
    (w : Window p A r j z) (block : ¬joint p A r j) :
    ∃ gate, Endgame.Ready g gate ∧ proper R g gate p A r j z ∧
      slice R gate n = slice R (Endgame.ideal g) n ∧
      ∀ D : Prog m, TraceTarget.Calculated D →
        ∃ x, Return D x ∧ exactOn S g gate x D := by
  let : Finite (Prog m) := finite_programs m
  let : Fintype (Prog m) := Fintype.ofFinite _
  have each (D : Prog m) : ∃ x, TraceTarget.Calculated D → Return D x := by
    by_cases paid : TraceTarget.Calculated D
    · obtain ⟨x,ok⟩ := compiled paid
      exact ⟨x,fun _ => ok⟩
    exact ⟨[],fun h => (paid h).elim⟩
  choose x forward using each
  let fixed := (Finset.univ : Finset (GateSelf.Vec n)).image (fun v => R (mask v))
  let tests := (Finset.univ : Finset (Bool × Bool)).image
    (fun b => query R p A r j z b.1 b.2)
  let J := (Finset.univ : Finset (Prog m × Addr m))
  let left := J.image (fun v => S (pair (x v.1) (ask v.2)))
  let right := J.image (fun v => S (pair (x v.1) (reserve v.2)))
  obtain ⟨d,ok,chosen⟩ := Endgame.finite_extension built (fixed ∪ (tests ∪ (left ∪ right)))
  have price (y) (h : y∈tests ∪ (left ∪ right)) : Plain.price y (g y) (d y)=1 :=
    ((Plain.tight (built y) _).mpr (chosen y (.inr (Finset.mem_union.mpr (.inr h))))).2
  refine ⟨d,ok,original built fp red ok w block (fun a b => ?_),?_,fun D paid =>
    ⟨x D,forward D paid,evaluate built lifted ok.2 (forward D paid) (fun u => ⟨?_,?_⟩)⟩⟩
  · exact price _ (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_univ _,rfl⟩)))
  · funext v
    exact congrArg Mask.bit (chosen (R (mask v)) (.inr (Finset.mem_union.mpr
      (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ v))))) _ (Endgame.root_valid _))
  · exact price _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
      (.inl (Finset.mem_image.mpr ⟨(D,u),Finset.mem_univ _,rfl⟩)))))
  exact price _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
    (.inr (Finset.mem_image.mpr ⟨(D,u),Finset.mem_univ _,rfl⟩)))))

def minimum (R : Bits → Bits) (gate : Three.Gate) {n : ℕ} (D : Net 1 n) :=
  IsGraph (slice R gate n) D ∧ ∀ L : Net 1 n, IsGraph (slice R gate n) L → D.cost≤L.cost

def fails (P : Prog m) (X : Bits) (R S g : Bits → Bits)
    (gate : Three.Gate) (p : Bits) (A : List Bits) (r j z : Bits) :=
  Return P X ∧ exactOn S g gate X P ∧
  reversed P (signal R gate p A r j z) ∧ ¬Transfer P (signal R gate p A r j z) ∧
  ∃ i, let u := liveRow P.alpha i
    (label P).target u=1 ∧ signal R gate p A r j z false (rightBit i)=false ∧
    reject S gate (pair X (ask u))=false ∧
    ∃ x y, Back X x (reserve u) ∧ Back X y (parent u) ∧
      x∉SolverImage.image X (4+m) ∧ y∈SolverImage.image X (4+m) ∧ x≠y

set_option maxHeartbeats 1400000 in
theorem minimum_case (built : ∀ x, Thread.Built x (g x)) (fp : R∈FP)
    (red : Parity.Reduction R) (lifted : ReversePrefix.Reduction S)
    (w : Window p A r j z) (block : ¬joint p A r j) :
    let n := fixedLen p A r j z
    ∃ gate, Endgame.Ready g gate ∧ proper R g gate p A r j z ∧
      (∃ D : Net 1 n, minimum R gate D) ∧
      ∀ D : Net 1 n, minimum R gate D →
        ∃ (a : Fin n → Wire (4+D.cost)) (P : Prog D.cost) (X : Bits),
          wires p A r j z a ∧ source D a P ∧ fails P X R S g gate p A r j z := by
  intro n
  obtain ⟨D,h,least⟩ := GateSelf.min_graph (slice R (Endgame.ideal g) n)
  obtain ⟨b,ok,yes,eq,all⟩ := fixed_first n D.cost built fp red lifted w block
  have low : minimum R b D := by rw [minimum,eq];exact ⟨h,least⟩
  refine ⟨b,ok,yes,⟨D,low⟩,fun L good => ?_⟩
  obtain ⟨a,literal⟩ := ports w L.cost
  obtain ⟨P,trace,prod,ans⟩ := TraceTarget.from_net L a
  have first : source L a P := ⟨trace,prod,ans⟩
  have size := le_antisymm (good.2 _ low.1) (low.2 _ good.1)
  have all' : ∀ C : Prog L.cost, TraceTarget.Calculated C →
      ∃ X, Return C X ∧ exactOn S g b X C := size.symm ▸ all
  obtain ⟨X,rev,test⟩ := all' P trace
  exact ⟨a,P,X,literal,first,rev,test,fail_network first literal good.1 yes rev test⟩

theorem global_network (s : Supply) (built : ∀ x, Thread.Built x (g x))
    (cheap : Three.ExactGate g gate) (lifted : ReversePrefix.Reduction S)
    (w : Window p A r j z) (last : event R g gate p A r j z M U)
    (D : Net 1 (fixedLen p A r j z))
    (net : IsGraph (slice R gate (fixedLen p A r j z)) D) :
    ∃ (a : Fin (fixedLen p A r j z) → Wire (4+D.cost)) (P : Prog D.cost) (X : Bits),
      wires p A r j z a ∧ source D a P ∧ Return P X ∧
      reversed P (signal R gate p A r j z) ∧ split s P X R S g gate p A r j z := by
  obtain ⟨a,literal⟩ := ports w D.cost
  obtain ⟨P,trace,prod,ans⟩ := TraceTarget.from_net D a
  have first : source D a P := ⟨trace,prod,ans⟩
  have old := (read_network first literal net).2
  obtain ⟨X,rev⟩ := compiled trace
  exact ⟨a,P,X,literal,first,rev,old,on_page s built cheap lifted last rev old⟩

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.finite_programs
#print axioms FinalWeave.Reverse.fixed_first
#print axioms FinalWeave.Reverse.minimum_case
#print axioms FinalWeave.Reverse.global_network

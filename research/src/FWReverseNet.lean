import FWReverseGlobal

/-! The old implementation may be an arbitrary network computing the
    full fixed input-length function, not just a circuit at four points.
    We retain its actual ordered products when forming the new target. -/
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
variable {n : ℕ}

def slice (R : Bits → Bits) (gate : Three.Gate) (n : ℕ) (v : GateSelf.Vec n) :=
  Mask.bit (reject R gate (mask v))

def wires (p : Bits) (A : List Bits) (r j z : Bits)
    (a : Fin n → Wire (4+m)) :=
  ∀ u : Addr m, mask (fun i => Wire.eval (a i) (data u)) =
    pack p (board A r j z (decide (u.1 0≠0)) (decide (u.1 1≠0)))

def source (D : Net 1 n) (a : Fin n → Wire (4+D.cost)) (P : Prog D.cost) :=
  TraceTarget.Calculated P ∧
  (∀ u, P.trace u = ActualTrace.gates D (fun i => Wire.eval (a i) (data u))) ∧
  (∀ u, (label P).out u = D.run (fun i => Wire.eval (a i) (data u)) 0)

theorem read_network {D : Net 1 n} {a : Fin n → Wire (4+D.cost)} {P : Prog D.cost}
    (old : source D a P) (literal : wires p A r j z a) (net : IsGraph (slice R gate n) D) :
    (∀ u, (label P).out u=asField (signal R gate p A r j z) u.1) ∧
    reversed P (signal R gate p A r j z) := by
  have eq (u : Addr D.cost) :
      (label P).out u=asField (signal R gate p A r j z) u.1 := by
    rw [old.2.2 u,net,slice,literal u]
    rfl
  exact ⟨eq,fun i => eq (OrthCore.swap (liveRow P.alpha i))⟩

/- Decide the entire ordinary slice before the addresses or the
    underlying circuit are known. Finite extension keeps that table
    literally unchanged, including all words outside the four tests. -/
set_option maxHeartbeats 1500000 in
theorem fixed_slice (n : ℕ) (built : ∀ x, Thread.Built x (g x)) (fp : R∈FP)
    (red : Parity.Reduction R) (lifted : ReversePrefix.Reduction S)
    (w : Window p A r j z) (block : ¬joint p A r j) (rev : Return C X) :
    ∃ gate, Endgame.Ready g gate ∧ proper R g gate p A r j z ∧ exactOn S g gate X C ∧
      slice R gate n = slice R (Endgame.ideal g) n := by
  let fixed := (Finset.univ : Finset (GateSelf.Vec n)).image (fun v => R (mask v))
  let tests := (Finset.univ : Finset (Bool × Bool)).image
    (fun b => query R p A r j z b.1 b.2)
  let left := (Finset.univ : Finset (Addr m)).image (fun u => S (pair X (ask u)))
  let right := (Finset.univ : Finset (Addr m)).image (fun u => S (pair X (reserve u)))
  obtain ⟨d,ok,chosen⟩ := Endgame.finite_extension built (fixed ∪ (tests ∪ (left ∪ right)))
  have price (y) (h : y∈tests ∪ (left ∪ right)) : Plain.price y (g y) (d y)=1 :=
    ((Plain.tight (built y) _).mpr (chosen y (.inr (Finset.mem_union.mpr (.inr h))))).2
  refine ⟨d,ok,original built fp red ok w block (fun x y => ?_),
    evaluate built lifted ok.2 rev (fun u => ⟨?_,?_⟩),?_⟩
  · exact price _ (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_univ _,rfl⟩)))
  · exact price _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
      (.inl (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)))))
  · exact price _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
      (.inr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)))))
  funext v
  exact congrArg Mask.bit (chosen (R (mask v)) (.inr (Finset.mem_union.mpr
    (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ v))))) _ (Endgame.root_valid _))

/-- One successful reverse implementation and one original acceptance
    that cannot be changed to a refusal on the basis of the target. -/
theorem fail_network {D : Net 1 n} {a : Fin n → Wire (4+D.cost)} {P : Prog D.cost}
    (old : source D a P) (literal : wires p A r j z a) (net : IsGraph (slice R gate n) D)
    (answers : proper R g gate p A r j z) (rev : Return P X) (test : exactOn S g gate X P) :
    reversed P (signal R gate p A r j z) ∧ ¬Transfer P (signal R gate p A r j z) ∧
    ∃ i, let u := liveRow P.alpha i
      (label P).target u=1 ∧ signal R gate p A r j z false (rightBit i)=false ∧
      reject S gate (pair X (ask u))=false ∧
      ∃ x y, Back X x (reserve u) ∧ Back X y (parent u) ∧
        x∉SolverImage.image X (4+D.cost) ∧ y∈SolverImage.image X (4+D.cost) ∧ x≠y := by
  have h := (read_network old literal net).2
  obtain ⟨i,_,_,hit,_⟩ := Parity.split_live P answers.2.1 h
  obtain ⟨x,y,backup,_,chosen,_,_,_,_,_,gone,kept,ne,_⟩ := change rev _ hit
  exact ⟨h,incompatible answers.2.1 h,i,hit,(answers.2.1 _ _).trans (Bool.false_and _),
    (test _).1.2.mpr hit,x,y,backup,chosen,gone,kept,ne⟩

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.read_network
#print axioms FinalWeave.Reverse.fixed_slice
#print axioms FinalWeave.Reverse.fail_network

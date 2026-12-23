import TraceTarget
import ReturnArrow
import ImagePath

/-!
# Same decision procedure, different invocation

An actual graph's orthogonal target can be read by the same correct 3SAT
reader from one compiled board. It cannot be read using any fixed affine
terminal connection on the original graph. Both statements hold together.
-/
namespace SelfRecognition
open GateSelf OrthCore ProgramGraph TraceTarget SolverImage
open PNP.Transfer (Reader Correct)
open PNP.PrefixLanguage (Live)
open ReaderGraph (atQ Path Blocked)
abbrev Bits := List Bool
variable {m : ℕ}

def ask (u : Addr m) : Bits := mask (data u) ++ [false]
def reserve (u : Addr m) : Bits := mask (data u) ++ [true]

def Encodes (P : Prog m) (x : Bits) :=
  ∀ u, Live x (reserve u) ∧ (Live x (ask u) ↔ (label P).target u = 1)

/-- Even seeing all the mask coordinates in a second ordinary query does
not grant a new terminal wire to the original implementation. -/
theorem encodable {P : Prog m} (h : Calculated P) : ∃ x, Encodes P x := by
  obtain ⟨C,_,hc⟩ := additional h
  let zero : Net 1 (4+m) := .done (fun _ => 0)
  have hzero (v) : zero.run v 0 = 0 := by simp [zero,Net.run,Wire.eval]
  obtain ⟨x,spec⟩ := one_board (d:=4+m) (n:=1) ((C.joinBits zero).leftOnly 1)
  refine ⟨x,fun u => ⟨(spec (data u)).1,?_⟩⟩
  have point (v : Vec 1) :
      (((C.joinBits zero).leftOnly 1).run (Fin.append (data u) v) 0 = 1 ∧
        ((C.joinBits zero).leftOnly 1).run (Fin.append (data u) v) 1 ≠ 1) ↔
      (label P).target u = 1 := by
    rw [Net.left_eval,Net.join_eval]
    change (C.run (data u) 0 = 1 ∧ zero.run (data u) 0 ≠ 1) ↔ _
    rw [hc,hzero];simp
  exact (spec (data u)).2.trans ⟨fun ⟨v,hv⟩ => (point v).mp hv,
    fun e => ⟨0,(point 0).mpr e⟩⟩

def reply (r : Reader) (x : Bits) (u : Addr m) : F :=
  if r.answers x (ask u) then 1 else 0

theorem exact_reply {r : Reader} (hr : Correct r) {P : Prog m} {x : Bits}
    (enc : Encodes P x) : reply r x = (label P).target := by
  funext u
  have e := (hr x (ask u)).trans (enc u).2
  exact (by decide : ∀ (b : Bool) (v : F), (b = true ↔ v = 1) →
    (if b then (1:F) else 0) = v) _ _ e

/-- The selection-side reading: each target bit is precisely the disappearance
of a selected backup when the two siblings merge. -/
theorem reverse_reply {P : Prog m} {x : Bits} (enc : Encodes P x) (u : Addr m) :
    ∃ w, Back x w (reserve u) ∧ w ∈ SolverImage.image x (4+m+1) ∧
      ((label P).target u = 1 ↔ w ∉ SolverImage.image x (4+m)) := by
  obtain ⟨w,hw⟩ := has_back (enc u).1
  refine ⟨w,hw,⟨_,by simp [reserve,mask_length],hw⟩,?_⟩
  have eq := survives (p:=mask (data u)) hw
  rw [mask_length] at eq
  exact (enc u).2.symm.trans (not_not.symm.trans (not_congr eq).symm)

/-- A contradiction follows if the graph can link two opposite answers.
The path is in the proposed reader's graph, not in the program graph. -/
theorem crossed {r : Reader} {P : Prog m} {x : Bits} (enc : Encodes P x)
    (u v : Addr m) (diff : (label P).target u ≠ (label P).target v)
    (link : Path r (atQ r x (ask u)) (atQ r x (ask v))) : Blocked r := by
  apply ImagePath.path_of_disagreement link
  intro e
  have same := (enc u).2.symm.trans (e.trans (enc v).2)
  exact diff ((by decide : ∀ a b : F, (a=1 ↔ b=1) → a=b) _ _ same)

/-- The original solver reads the orthogonal weave as a *new* query and
simultaneously has the two anchors separated. No extra budget is assumed. -/
theorem real_read {r : Reader} (hr : Correct r) {P : Prog m} (h : Calculated P) :
    ∃ x, Encodes P x ∧ reply r x = (label P).target ∧
      ¬ Free P (reply r x) ∧ ¬ Blocked r := by
  obtain ⟨x,hx⟩ := encodable h
  have eq := exact_reply hr hx
  exact ⟨x,hx,eq,by rw [eq];exact not_free P,ReaderGraph.no_path hr⟩

/-- Fix the assumed reader, take its OWN minimum answer slice, extract its
actual products, and requery that reader. The equality of readers does not
identify the arguments or the resulting circuit with the old evaluation. -/
theorem its_own (he : Complexity.P = Complexity.NP) :
    ∃ r : Reader, Correct r ∧ ∀ n d, ∃ C : Net 1 (n+d),
      GateSelf.OwnReader.Minimal (GateSelf.OwnReader.slice r n d) C ∧
      ∀ ports : Fin (n+d) → Wire (4+C.cost), ∃ P : Prog C.cost,
        (∀ u, P.trace u = ActualTrace.gates C (fun j => Wire.eval (ports j) (data u))) ∧
        (∀ u, (label P).out u = GateSelf.OwnReader.slice r n d
          (fun j => Wire.eval (ports j) (data u))) ∧
        ∃ x, Encodes P x ∧ reply r x = (label P).target ∧
             ¬ Free P (reply r x) ∧ ¬ Blocked r := by
  obtain ⟨r,hr,all⟩ := GateSelf.OwnReader.from_collapse he
  refine ⟨r,hr,fun n d => ?_⟩
  obtain ⟨C,hm,_⟩ := all n d
  refine ⟨C,hm,fun ports => ?_⟩
  obtain ⟨P,paid,trace,ans⟩ := from_net C ports
  exact ⟨P,trace,fun u => (ans u).trans (hm.1 _),real_read hr paid⟩
end SelfRecognition

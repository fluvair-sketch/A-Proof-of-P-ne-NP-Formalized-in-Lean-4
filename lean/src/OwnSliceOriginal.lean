import OwnSliceGuard
import OwnSliceCubic

/-! Return from the clipped circuit to the exact byte strings of
the old N^3 language. These are all original tests, including every
FORBID, with the original budget. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {j t R H : ℕ} (A : TM j) (x : Qualified A)
  {C : RawCircuit} {f : Cfg 1 (machine A).toTM.Q}

def Decoded (P : Packet) (t : ℕ) (r : Bits) :=
  ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v)

theorem unique {P : Packet} {r : Bits} {s t : ℕ}
    (a : Decoded P t r) (b : Decoded P s r) : t=s := by
  obtain ⟨_,_,_,x⟩ := a
  obtain ⟨_,_,_,y⟩ := b
  exact (Trial.closure.inj (Option.some.inj (x.symm.trans y))).1

def Boundary (t R : ℕ) (f : Cfg 1 (machine A).toTM.Q) (r : Bits) :=
  let P := packet A x
  ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧
    Staged.active P t m a v ∧ Motion.same (Physical.model A) m (viewMeta f) ∧
    v (.inr false)=(f.work 0).read ∧ v (.inr true)=f.output.read ∧
    ∀ i, a i∈Motion.watch R → v (.inl i)=viewCell f (a i)

theorem decode {r : Bits} (h : Boundary A x t R f r) : Decoded (packet A x) t r := by
  obtain ⟨m,a,v,e,_⟩ := h
  exact ⟨m,a,v,e⟩

theorem worker (C : RawCircuit) (r : Bits) :
    Shore.rawTest ((family A).packet x) C.encode r=[true] ↔
      clears (packet A x).D (packet A x).w (packet A x).d (packet A x).cfg (packet A x).state C r := by
  change Shore.rawTest (Shore.page A x.val) C.encode r=[true] ↔ _
  rw [Shore.worker,Shore.time_level]
  exact ⟨fun h => (List.cons.inj h).1,fun h => congrArg (fun b => [b]) h⟩

theorem boundary_iff (e : EndAt A x t R f C) (r : Bits) :
    Shore.rawTest ((family A).packet x) C.encode r≠[true] ↔ Boundary A x t R f r := by
  rw [ne_eq,worker]
  exact fails_iff (P:=packet A x) (Physical.correct A) e.path e.live e.small
    (Size.initial A x) (Size.spare A x) e.exactRead r

def reply (p : Bits) (R : Bits → Bits) :=
  ∀ c : Bits, c.length≤p.length^3 →
    (R c).length=Shore.width p ∧ Shore.rawTest p c (R c)≠[true]

theorem mandatory {F : Bits → Bits} (honest : Coast.uniformRow Shore.dom Shore.body Shore.width F) :
    reply ((family A).packet x) (fun c => F (pair ((family A).packet x) c)) := by
  let p := (family A).packet x
  have valid : p∈Shore.dom := NativeSafety.uniformCompactDomain_own A x.val
  intro c small
  have no : ¬Coast.Good Shore.body Shore.width p c := fun yes => Own.no A x ⟨valid,c,small,yes⟩
  obtain ⟨size,bad⟩ := (honest p valid c).mp no
  exact ⟨size,fun hit => bad ((Shore.applies p c _).mpr ⟨valid,hit⟩)⟩

theorem answer {F : Bits → Bits} (honest : reply ((family A).packet x) F)
    (e : EndAt A x t R f C) (low : original A x C) :
    Boundary A x t R f (F C.encode) :=
  (boundary_iff A x e _).mp (honest _ low.2).2

theorem missed {S : Finset Bits} (e : EndAt A x t R f C) (low : original A x C)
    (hole : ∀ r∈S, ¬Boundary A x t R f r) :
    Shore.fits ((family A).packet x) S := by
  refine ⟨C.encode,low.2,fun r h => ?_⟩
  exact Classical.byContradiction fun fail => hole _ h ((boundary_iff A x e r).mp fail)

theorem short {F : Bits → Bits} (honest : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (e : EndAt A x t R f C) (low : original A x C)
    (hole : ¬Boundary A x t R f (F (pair ((family A).packet x) C.encode))) :
    Coast.Eligible Shore.dom Shore.body Shore.width ((family A).packet x) C.encode := by
  let p := (family A).packet x
  have valid : p∈Shore.dom := NativeSafety.uniformCompactDomain_own A x.val
  refine ⟨valid,low.2,?_⟩
  by_contra failure
  have bad := (honest p valid C.encode).mp failure
  exact hole ((boundary_iff A x e _).mp (fun good =>
    bad.2 ((Shore.applies _ _ _).mpr ⟨valid,good⟩)))

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.boundary_iff
#print axioms CoastlineQ.Own.Slice.mandatory
#print axioms CoastlineQ.Own.Slice.short

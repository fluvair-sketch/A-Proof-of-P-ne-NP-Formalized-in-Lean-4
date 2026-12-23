import HistoryFast
import CarryResult
import RowCodec

/-! One external, declared construction over the full current input.
The trajectory changes when the first output cell enters or leaves
the symbol one. A second pass reuses that same orientation. Both
halves have the same duration. The reversed pass is a control.
All geometry is carried by a fixed auxiliary panel family. -/
namespace KnotRoundTrip.Next.History
open Complexity
open scoped Classical
noncomputable section
open B2 (Diagram)
open Coherence.High (strand active clear)
open Spot.Ordered.Screen (slide)

def bits (b : Bool) (v : Diagram) := v.flatMap fun a => if a=b then [a] else []

theorem exponent (v : Diagram) :
    B2.exp v=((bits true v).length:ℤ)-(bits false v).length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [B2.exp,ih]
    cases a <;> simp [bits,B2.step] <;> omega

theorem fast_read {f : W → W} (h : f∈FP) : FPPred (fun x => 0<B2.exp (f x)) := by
  have p (b) : bits b∈FP := RowCodec.flatMap_mem_FP _
  have t (b) := UnaryFn.length (mem_FP_comp h (p b))
  refine (FPPred.lt (t false) (t true)).of_iff fun z => ?_
  rw [exponent];simp

def board (x : W) := List.replicate 8 false++x
theorem large (x : W) : 8≤(board x).length := by simp [board]
theorem panel : (fun x => Spot.Free.board (board x))∈FP := by
  have t : board∈FP := Cobham.appendFn_mem_FP (constFn_mem_FP (List.replicate 8 false)) id_mem_FP
  have r := mem_FP_comp t Spot.Free.board_fp
  exact r

def projected (x : W) (u v : Diagram) :=
  slide (clear (board x)) (strand (board x) false u) (strand (board x) false v)
def unrestricted (x : W) (u v : Diagram) :=
  slide (active (board x)) (strand (board x) false u) (strand (board x) false v)

theorem reading (x u v) : projected x u v ↔ B2.exp u=B2.exp v :=
  Coherence.High.screen (large x)
theorem visible (x u v) : unrestricted x u v ↔ B2.exp u%2=B2.exp v%2 :=
  Coherence.High.whole (large x)

variable {r : ℕ} (M : TM r) (T : ℕ → ℕ)
def represents (rel : W → Diagram → Diagram → Prop) (M : TM r) (T : ℕ → ℕ)
    (f : W → Diagram) :=
  ∀ x, ∃ d, presents M T x d ∧ rel x (d++d) (f x)

def normal (L : Language) (x : W) : Diagram := if x∈L then [true,true] else []

theorem behavior {L : Language} (p : M.DecidesInTime L T) {x : W} {d : Diagram}
    (v : presents M T x d) :
    projected x (d++d) (normal L x) ∧ projected x (d++inverse d) [] ∧
    (projected x (d++d) [] ↔ x∉L) ∧ unrestricted x (d++d) [] ∧
    (B2.links (B2.exp (d++d)) 1 ↔ x∈L) := by
  have e := (agrees M p v).2
  simp only [reading,visible,B2.links,B2.stack,opposite,e,normal]
  by_cases a : x∈L <;> simp [a,B2.exp,B2.step]

theorem accessible {L : Language} (p : M.DecidesInTime L T) :
    (∃ f∈FP, represents projected M T f) ↔ L∈P := by
  constructor
  · rintro ⟨f,h,e⟩
    apply FPPred.mem_P
    refine (fast_read h).of_iff (q:=fun x => x∈L) ?_
    intro x
    obtain ⟨d,w,r⟩ := e x
    rw [←(reading x _ _).mp r,B2.stack,(agrees M p w).2]
    by_cases a : x∈L <;> simp [a]
  intro h
  have q : FPPred (fun x => x∈L) := exists_decisionFn_of_mem_P h
  refine ⟨normal L,q.ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _),fun x => ?_⟩
  obtain ⟨d,v⟩ := realized p x
  exact ⟨_,v,(behavior M T p v).1⟩

theorem free {L : Language} (p : M.DecidesInTime L T) :
    (fun _ : W => ([] : W))∈FP ∧ represents unrestricted M T (fun _ => []) := by
  refine ⟨constFn_mem_FP _,fun x => ?_⟩
  obtain ⟨d,v⟩ := realized p x
  exact ⟨_,v,(behavior M T p v).2.2.2.1⟩

theorem coincide {s : ℕ} (N : TM s) (U : ℕ → ℕ) {L : Language}
    (p : M.DecidesInTime L T) (q : N.DecidesInTime L U) {x : W} {d e : Diagram}
    (v : presents M T x d) (w : presents N U x e) :
    projected x d e ∧ projected x (d++d) (e++e) := by
  have t := (agrees M p v).2.trans (agrees N q w).2.symm
  exact ⟨(reading _ _ _).mpr t,(reading _ _ _).mpr (by rw [B2.stack,B2.stack,t])⟩

end
end KnotRoundTrip.Next.History

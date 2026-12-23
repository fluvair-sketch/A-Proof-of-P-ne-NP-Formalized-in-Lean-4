import JLocalGate
import Complexitylib.Classes.P.BoundedQuant

/-! A polynomial number of trials indexed by the source. One program
evaluates the entire family. In the separation direction, the same
extra address and the same explicit positive witness work for all
of them, and for all eight corners. -/
namespace KnotRoundTrip.Next.Jones.Laurent.Batch
open Complexity BarrierRoundTrip Brunnian
open Thread (Public Built ports allowed)
open Plain (price sound)
open Stars (W edge)
open Register (origin)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

structure Family (g : W → W) where
  width : W → ℕ
  bounded : UnaryFn width
  populated : ∀ x, 0<width x
  test : W → ℕ → W → Bool
  uniform : FPPred (fun z => test (pairFst (pairFst z))
    (pairSnd (pairFst z)).length (pairSnd z)=true)
  safe : ∀ x, ∀ i<width x, sound x (g x) (test x i)

variable {g : W → W} (p : Family g)

def covers (x : W) := ∃ i<p.width x, p.test x i (origin x)=false

theorem fast : FPPred (covers p) := by
  have h := p.uniform.comp (mem_FP_pair id_mem_FP
    (mem_FP_comp pairFst_mem_FP (Shores.repeated_fp false)))
  apply (FPPred.exists_lt p.bounded h.not).of_iff
  intro x
  simp [covers,origin]

theorem truthful (b : ∀ x, Built x (g x)) (x : W) (yes : covers p x) :
    x∈SAT.ThreeSAT.language := by
  obtain ⟨i,t,h⟩ := yes
  exact (Plain.zero_live (b _)).mp (p.safe _ i t _ (allowed.mpr List.length_replicate) h)

def Seen (y : W) (d : W → Bool) (x a w : W) (i : Corner) :=
  Plain.weight y a=1 ∧
  Coefficient (Gate.test y a d i false (Pinned.easy++a)) (-48) ∧
  (∀ v, Gate.test y a d i true v=0) ∧
  Plain.weight y (origin x)=0 ∧
  Coefficient (Gate.test y (origin x) d i false (Pinned.easy++origin x)) (-48) ∧
  Coefficient (Gate.test y (origin x) d i true w) (-48) ∧
  Gate.test y (origin x) d i true w≠0 ∧ 3≤price x y d ∧ Union.mark x y d i true≠0

def Together (B : ℕ) :=
  ∃ x a w : W, B≤x.length ∧ x∈SAT.ThreeSAT.language ∧ Shores.hole (g x) a ∧
    Shores.side a=true ∧ a≠origin x ∧ edge (g x) (origin x) w ∧
    ∀ j<p.width x, ∀ i : Corner, Seen (g x) (p.test x j) x a w i

theorem simultaneous (b : ∀ x, Built x (g x)) (sep : P≠NP) (B : ℕ) : Together p B := by
  obtain ⟨z,truth,no⟩ := Edge.missing 1 B sep _ (fast p) (truthful p b)
  let x := Edge.instanceOf 1 B z
  have size : B≤x.length := (Edge.short 1 B truth).1
  have good := (Edge.reduction 1 B z).mp truth
  have live : Stars.live (g x) (origin x) := (Plain.zero_live (b x)).mpr good
  obtain ⟨a,r,_⟩ := Thread.unique (b x)
  have diff : a≠origin x := by intro e;exact r.2 (e.symm ▸ live)
  have side := (Thread.answer ((Thread.missing (b x) a).mp r)).1.mpr good
  obtain ⟨w,h⟩ := live
  refine ⟨x,a,w,size,good,r,side,diff,h,fun j t i => ?_⟩
  have off : p.test x j (origin x)=true := Bool.eq_true_of_not_eq_false (fun y => no ⟨j,t,y⟩)
  obtain ⟨k,u,_,q,_⟩ := Gate.anomaly (b _) (p.safe x j t) i r
  exact ⟨k,u,q,Gate.other (b _) (p.safe x j t) i h off⟩

def one {d : Register.Gate} (fp : Public d) (h : ∀ x, sound x (g x) (d x)) : Family g where
  width := fun _ => 1
  bounded := UnaryFn.const 1
  populated := fun _ => Nat.one_pos
  test := fun x _ => d x
  uniform := (fp.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    pairSnd_mem_FP)).of_iff fun _ => by simp
  safe := fun x _ _ => h x

theorem question (fp : g∈FP) (b : ∀ x, Built x (g x)) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ q : Family g, ∀ B, Together q B) ∧
    (P≠NP ↔ ∀ q : Family g, ∀ B, Together q B) := by
  have iff' : P≠NP ↔ ∀ q : Family g, ∀ B, Together q B := by
    refine ⟨fun h q => simultaneous q b h,?_⟩
    intro every eq
    obtain ⟨d,t,v⟩ := (Plain.precise_iff fp b).mpr eq
    let q := one t (fun x => (v x).1)
    obtain ⟨x,_,_,_,_,_,_,_,_,h⟩ := every q 0
    have s := h 0 (q.populated _) Weave.OddCube.origin
    have z : 3≤price x (g x) (d x) := s.2.2.2.2.2.2.2.1
    exact not_lt_of_ge z (v x).2
  exact ⟨Positive.Lap.r1_strength.trans iff',iff'⟩

end
end KnotRoundTrip.Next.Jones.Laurent.Batch

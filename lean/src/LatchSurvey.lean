import LatchSamples

/-! A strict 20/20 result in the fixed window and a strict 20/19
result after moving a single sample position. The weak comparison
is always 20/20. All are measurements on one and the same formula. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

open Finset
open Register (Gate)
open Plain (sound price)
open Reverse (slots norm firstSet)
open Fence (Row panel)
variable {g C : W → W}

def watch (F : W → Finset W) : Gate := fun z a => decide (a∈F z)
def survey (F : W → Finset W) (z : W) : Gate := Center.atCenter (watch F) z

theorem name_fp (i : ℕ) : (fun z => fixedName z i)∈FP := Carrier.address_fp (compiler false)
    (Seam.toggle_fp (Spot.Ordered.wires_fp i) (UnaryFn.const 0))

attribute [local irreducible] top fixedName emit

theorem gate_fast : Public (watch seats) := by
  have p (S : Finset ℕ) : FPPred (fun z => pairSnd z∈S.image (fixedName (pairFst z))) := by
    induction S using Finset.induction_on with
    | empty => exact (FPPred.const False).of_iff fun _ => by simp
    | insert i s _ ih =>
      have e := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (name_fp i))
      exact (e.or ih).of_iff fun _ => by simp
  exact (p (range 10)).of_iff fun _ => decide_eq_true_iff.symm

theorem read_all {Z V : W → W} (p : Z∈FP) (q : V∈FP) :
    FPPred (fun z => V z∈seats (Z z)) := by
  have k := gate_fast.comp (mem_FP_pair p q)
  refine k.of_iff fun z => ?_
  simp only [watch,pairFst_pair,pairSnd_pair,decide_eq_true_iff]

theorem tracked (z v : W) :
    v∈refresh z ↔
     (top z∈seats z ∧ v∈seats z) ∨
     (top z∉seats z ∧ (v=top z ∨ v≠fixedName z 9 ∧ v∈seats z)) := by
  by_cases h : top z∈seats z <;> simp [refresh,h]

theorem follow_fast : Public (watch refresh) := by
  have v := read_all pairFst_mem_FP (mem_FP_comp pairFst_mem_FP top_fp)
  have p := read_all pairFst_mem_FP pairSnd_mem_FP
  have e := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP top_fp)
  have d := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (name_fp 9))
  refine ((v.and p).or (v.not.and (e.or (d.not.and p)))).of_iff fun z => ?_
  rw [watch,decide_eq_true_iff,tracked];rfl

theorem seats_eq {F : W → Finset W} (h : ∀ a∈F z, candidate x a) :
    firstSet (survey F z) x=F z := by
  ext a
  rw [Reverse.first_mem,Reverse.selected,survey,Center.atCenter,watch,decide_eq_true_iff]
  exact and_iff_left_of_imp (h _)

theorem generic {x y m r : W} {P : Prop} [Decidable P] (A : Gate)
    (b : Built x y) (c : Positive.compiled x m) (h : best x r)
    (n : (firstSet A x).card=10) (p : A x r=true ↔ P) :
    (sound x y (A x) ↔ P) ∧
    (slots A x m true false).card=20 ∧
    (slots A x m true true).card=(if P then 19 else 20) ∧
    (∀ s, (slots A x m false s).card=20) ∧
    price x y (norm A x)=(if P then 19 else 21) := by
  obtain ⟨l,_,t⟩ := counts c A
  rw [n] at l t
  obtain ⟨a,u,_⟩ := balance c b h A
  have v := (includes_max b h A).trans p
  refine ⟨v,l,?_,t,?_⟩ <;> by_cases o : P
  · simp only [ite_eq_left o];rw [ite_eq_left (p.mpr o)] at a;omega
  · simp only [ite_eq_right o];rw [ite_eq_right (mt p.mp o)] at a;omega
  · simp only [ite_eq_left o];rw [ite_eq_left (p.mpr o)] at a u;omega
  · simp only [ite_eq_right o];rw [ite_eq_right (mt p.mp o)] at a u;omega

theorem solved_window {x y m r : W} (A : Gate)
    (b : Built x y) (c : Positive.compiled x m) (h : best x r)
    (n : (firstSet A x).card=10) (p : A x r=true) :
    sound x y (A x) ∧ Reverse.Counts A x m 19 ∧
      (∀ a, Reverse.missing A x a ↔ a=r) := by
  have s := (includes_max b h A).mpr p
  obtain ⟨i,j,_⟩ := Reverse.original (D:=A) b s
  have q : price x y (norm A x)=19 := by omega
  exact ⟨s,Reverse.count_at c b s q,fun a =>
    (Reverse.obligatory b s).trans ⟨fun e => (Thread.max_unique _).unique e h,
      fun e => e.symm ▸ h⟩⟩

theorem fixed_test (b : ∀ y, Built y (g y)) (c : ∀ y, Positive.compiled y (C y))
    (l : 8≤w.length) (d : Bool) :
    let z := board w
    let x := emit d z
    let A := survey seats z
    (sound x (g x) (A x) ↔ split z) ∧
    (slots A x (C x) true false).card=20 ∧
    (slots A x (C x) true true).card=(if split z then 19 else 20) ∧
    (∀ s, (slots A x (C x) false s).card=20) ∧
    price x (g x) (norm A x)=(if split z then 19 else 21) := by
  let z := board w
  let x := emit d z
  let A := survey seats z
  have f : firstSet A x=seats z := seats_eq (fun _ => accepted l d)
  have p : A x (top z)=true ↔ split z := decide_eq_true_iff.trans (inside_iff w)
  exact generic A (b x) (c x) (best_all d z) ((congrArg card f).trans (number z)) p

attribute [local irreducible] refresh seats

theorem admitted_ticket (z x : W) (h : best x (top z)) (k : ∀ a∈seats z, candidate x a)
    (a : W) (p : a∈refresh z) : candidate x a :=
  ((refreshed z).2.2 a p).elim (fun t => t.symm ▸ h.1) (k a)

theorem moved_test (b : ∀ y, Built y (g y)) (c : ∀ y, Positive.compiled y (C y))
    (l : 8≤w.length) (d : Bool) :
    let z := board w
    let x := emit d z
    let A := survey refresh z
    sound x (g x) (A x) ∧ Reverse.Counts A x (C x) 19 ∧
      (∀ a, Reverse.missing A x a ↔ a=top z) := by
  let z := board w
  let x := emit d z
  let A := survey refresh z
  have n := (refreshed z).1
  have t := (refreshed z).2.1
  have k := admitted_ticket z x (best_all d z) (fun _ => accepted l d)
  have j := seats_eq (z:=z) (x:=x) (F:=refresh) k
  have u : A x (top z)=true := by
    change decide (top z∈refresh z)=true
    exact decide_eq_true t
  exact solved_window A (b x) (c x) (best_all d z) ((congrArg card j).trans n) u

theorem rectangle {m : ℕ} (l : 3≤m) (u v : Row m) :
    ∃ g∈FP, ∃ C∈FP, (∀ y, Built y (g y)) ∧ (∀ y, Positive.compiled y (C y)) ∧
      ∀ d, let z := panel u v
        let x := emit d z
        let A := survey seats z
        let B := survey refresh z
        (sound x (g x) (A x) ↔ u=v) ∧
        (slots A x (C x) true true).card=(if u=v then 19 else 20) ∧
        price x (g x) (norm A x)=(if u=v then 19 else 21) ∧
        sound x (g x) (B x) ∧ Reverse.Counts B x (C x) 19 := by
  obtain ⟨g,p,b⟩ := Thread.build
  obtain ⟨c,f,h⟩ := Positive.build
  have e : 8≤(Fence.task u v).length := by rw [Fence.task_length];omega
  refine ⟨g,p,c,f,b,h,fun d => ?_⟩
  obtain ⟨s,_,r,_,q⟩ := fixed_test b h e d
  obtain ⟨a,t,_⟩ := moved_test b h e d
  have y : split (board (Fence.task u v)) ↔ u=v := panel_test (by omega) u v
  simp only [y] at s r q
  exact ⟨s,r,q,a,t⟩
end
end KnotRoundTrip.Next.Latch

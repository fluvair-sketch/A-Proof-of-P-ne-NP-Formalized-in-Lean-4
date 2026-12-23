import OwnLineageWalkBuild

/-! Equal prefixes through the first mixed choice. After that row
the two chains may differ. Every level still has a false witness
containing either preselected physical address. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Backward
open scoped Classical
noncomputable section

variable {P : Packet} {S : Set Bits} {t h : ℕ} {a : Addr} {n : Node P}

namespace Walk
variable (W : Walk P S t h a n)

structure Together (i : ℕ) : Prop where
  same : ∀ j, (W.node j i).n=(W.node 0 i).n
  addr : ∀ j, (W.node j i).a=a
  focus : ∀ j, (W.node j i).slot=j

theorem picks {i : ℕ} (l : i<h) (together : W.Together i) (j : Fin 2) :
    W.pick j i=W.pick 0 i :=
  W.common j 0 i l ((together.addr j).trans (together.addr 0).symm) (together.same j)

theorem shared {s : ℕ} (l : s≤h) (before : ∀ i<s, (W.pick 0 i).side=none) :
    W.Together s := by
  induction s with
  | zero =>
    constructor <;> intro j <;> simp only [W.root]
  | succ i ih =>
    have prior := ih (by omega) (fun k u => before k (by omega))
    have next (j : Fin 2) :
        W.node j (i+1)=⟨(W.log 0 i).pre,a,j⟩ := by
      rw [W.next j i l,W.picks l prior j,Pick.apply,before i (by omega)]
      simp only [Focus.follow,prior.addr,prior.focus,log]
    constructor <;> intro j <;> simp only [next]

/-- On the branching row the old target pair is true. Both new
pairs keep distinct original slots and use exactly the same third
address and conflicting old value. -/
structure Split (i : ℕ) (f : Cfg 1 P.D.toTM.Q) (b : Bool) : Prop where
  real : (W.log 0 i).pre.real (t-(i+1)) a
  chosen : (W.pick 0 i).side=some b
  witness : Conflict P S (t-(i+1)) (h-(i+1)) a (W.log 0 i) f b
  mixed : ∀ j, W.node j (i+1)=
    ⟨(W.log 0 i).mixed b j,(W.log 0 i).pair a b j,0⟩
  distinct : (W.node 0 (i+1)).a≠(W.node 1 (i+1)).a

theorem branch {i : ℕ} (l : i<h) (together : W.Together i)
    (switch : (W.pick 0 i).side≠none) : ∃ f b, W.Split i f b := by
  obtain ⟨b,eq⟩ := Option.ne_none_iff_exists'.mp switch
  have why := (W.sound 0 i l).reason
  rw [eq,together.addr] at why
  obtain ⟨f,conflict⟩ := why
  have next (j : Fin 2) : W.node j (i+1)=
      ⟨(W.log 0 i).mixed b j,(W.log 0 i).pair a b j,0⟩ := by
    rw [W.next j i l,W.picks l together j,Pick.apply,eq]
    simp only [Focus.replace,together.addr,together.focus,log]
  refine ⟨f,b,⟨f,(probeExact_iff _ _ _ _).mpr conflict.trace,conflict.header,conflict.truePair⟩,
    eq,conflict,next,?_⟩
  rw [next,next]
  intro same
  have head : a 0=a 1 := congrFun same 0
  exact (by decide : (0 : Fin 2)≠1) ((distinctB_correct _).mp conflict.kept.active.2.2.1 head)

/-- Either the entire pair stays false, or both selected paths
use the same first mixed row. No common tail is required. -/
theorem fork :
    ((∀ i<h, (W.pick 0 i).side=none) ∧ (∀ i≤h, W.Together i) ∧
      ∀ i<h, ∀ j, W.log j i=W.log 0 i) ∨
    ∃ i<h, (∀ u < i, (W.pick 0 u).side=none) ∧
      (∀ u ≤ i, W.Together u) ∧ (∀ u ≤ i, ∀ j, W.log j u=W.log 0 u) ∧
      ∃ f b, W.Split i f b := by
  by_cases found : ∃ i, i<h ∧ (W.pick 0 i).side≠none
  · let i := Nat.find found
    have first : i<h ∧ (W.pick 0 i).side≠none := Nat.find_spec found
    have before (u : ℕ) (l : u < i) : (W.pick 0 u).side=none :=
      Classical.byContradiction (fun e => Nat.find_min found l ⟨l.trans first.1,e⟩)
    have all (u : ℕ) (l : u ≤ i) := W.shared (l.trans first.1.le)
      (fun k v => before k (v.trans_le l))
    exact .inr ⟨i,first.1,before,all,fun u l j =>
      congrArg Pick.row (W.picks (l.trans_lt first.1) (all u l) j),
      W.branch first.1 (all _ le_rfl) first.2⟩
  have before (i : ℕ) (l : i<h) : (W.pick 0 i).side=none :=
    Classical.byContradiction (fun e => found ⟨i,l,e⟩)
  have all (i : ℕ) (l : i≤h) := W.shared l (fun k v => before k (v.trans_le l))
  exact .inl ⟨before,all,fun i l j => congrArg Pick.row (W.picks l (all i l.le) j)⟩

include W in
/-- At every age one can name either root address first. The
partner, slot and metadata are allowed to depend on that choice. -/
theorem at_age (j : Fin 2) (i : ℕ) (l : i≤h) :
    ∃ (m : Meta P.D.toTM.Q) (b : Addr) (v : Ink) (k : Fin 2),
      b k=a j ∧ NativeFits P.w (t-i) m b ∧
      query P.D P.w (t-i) m b v∈layer P S (h-i) ∧
      query P.D P.w (t-i) m b v∈S ∧
      ¬ActualTraceInv P.D.toTM P.cfg (t-i) m b v := by
  have ok := W.valid j i l
  exact ⟨(W.node j i).n.ctrl,(W.node j i).a,(W.node j i).n.values,
    (W.node j i).slot,W.loc j i l,ok.fit,ok.support,ok.admitted,ok.bad⟩

end Walk

/-- A root already supplied by either of the price alternatives
yields both walks from the same base. -/
theorem Ticket.walk {j : ℕ} {A : TM j} {x : Qualified A} (tick : Ticket A x t h S)
    (base : closed (packet A x) (view (packet A x) S)) :
    Nonempty (Walk (packet A x) S t h (high (verdictAddr j)) ⟨Park.header A,ink⟩) := by
  obtain ⟨le,bad,C,r⟩ := tick
  have f := C.fits 0 (Nat.zero_le _)
  have u := C.support 0 (Nat.zero_le _)
  rw [C.root] at f u
  have ok := (Own.legal A x).2
  exact Lineage.walk ok.stateFits ok.space base le r.time f u bad

end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.Walk.fork
#print axioms CoastlineQ.Own.Lineage.Walk.at_age
#print axioms CoastlineQ.Own.Lineage.Ticket.walk

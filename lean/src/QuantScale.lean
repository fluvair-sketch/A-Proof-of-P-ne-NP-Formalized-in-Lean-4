import QuantCombine

/-! Quantify over an unbounded family of packets of one fixed
machine. A failed estimate cannot hide behind a different culprit
at every size: one fixed class is costly at arbitrarily large sizes.
The result is along a cofinal subsequence, not eventually at every n. -/
namespace CoastlineQ.Quant.Scale
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native (Bits width)
open scoped Classical
noncomputable section

def frequent {X : Type} (n : X → ℕ) (R : X → Prop) :=
  ∀ m, ∃ x, m≤n x ∧ R x

theorem pin {X Y : Type} (n : X → ℕ) (S : Finset Y) (R : X → Y → Prop)
    (h : frequent n (fun x => ∃ u∈S, R x u)) :
    ∃ u∈S, frequent n (fun x => R x u) := by
  by_contra! no
  have cutoff (u : Y) : ∃ k, u∈S → ∀ x, k≤n x → ¬R x u := by
    by_cases mem : u∈S
    · have g := no u mem
      unfold frequent at g
      push Not at g
      obtain ⟨m,w⟩ := g
      exact ⟨m,fun _ => w⟩
    · exact ⟨0,fun e => (mem e).elim⟩
  choose k stop using cutoff
  obtain ⟨x,l,u,m,r⟩ := h (S.sup k)
  exact stop u m x ((Finset.le_sup (f:=k) m).trans l) r

/-- Size is the original bit length, not the time and not the
length of a board expanded by a reduction. The index type can
already have been restricted to the qualified own packets. -/
structure Family (D : TMDesc) (X : Type) where
  packet : X → Bits
  start : X → Cfg 1 D.toTM.Q
  deadline : X → ℕ
  state : X → ℕ → Option D.toTM.Q
  phase : X → NativeJoin.Stage D.toTM.Q
  flag : X → BoolFormula

variable {X : Type} {D : TMDesc} (F : Family D X)
def n (x : X) := (F.packet x).length
def atPacket (x : X) : Packet :=
  ⟨D,2*n F x+3,F.deadline x,F.start x,F.state x⟩
def wins (x : X) := Staged.issued (atPacket F x) id (F.phase x) (n F x)

structure Ready (a : ℕ) : Prop where
  valid : ∀ x, Staged.Timing (atPacket F x) (F.phase x)
  flag : ∀ x, Print.StageFits D (2*n F x+3) (F.phase x) (F.flag x)
  size : ∀ x, (F.flag x).size≤a*n F x

open Groups
variable {F} {a : ℕ} {L : Language}

theorem fixed_job (ready : Ready F a) (rel : Origin.reliable D.toTM L)
    (many : frequent (n F) (fun x => ¬wins F x)) :
    ∃ i∈jobs D.toTM L, frequent (n F) (fun x =>
      ¬single (atPacket F x) (F.phase x) i (Rate.share (n F x) (jobs D.toTM L).card)) := by
  let K := (jobs D.toTM L).card
  obtain ⟨N₀,h⟩ := Rate.eventually K a
  apply pin
  intro m
  obtain ⟨x,g,no⟩ := many (max m N₀)
  obtain ⟨e,r,c⟩ := h (n F x) ((max_le_iff.mp g).2)
  refine ⟨x,(max_le_iff.mp g).1,?_⟩
  by_contra! all
  apply no
  exact Groups.uniform (ready.valid x) rel (ready.flag x) rfl e r ((ready.size x).trans c) all

/-- The same class defeats every fixed linear coefficient. A
different witness or predicate may be tried at each packet. -/
theorem beyond_linear (ready : Ready F a) (rel : Origin.reliable D.toTM L)
    (many : frequent (n F) (fun x => ¬wins F x)) :
    ∃ i∈jobs D.toTM L, ∀ b : ℕ, frequent (n F)
      (fun x => ¬single (atPacket F x) (F.phase x) i (b*n F x)) := by
  obtain ⟨i,u,v⟩ := fixed_job ready rel many
  refine ⟨i,u,fun b k => ?_⟩
  obtain ⟨m,s⟩ := Rate.eventually (jobs D.toTM L).card b
  obtain ⟨x,l,t⟩ := v (max k m)
  obtain ⟨p,w⟩ := max_le_iff.mp l
  refine ⟨x,p,fun ⟨G,legal,cost,h⟩ => t ⟨G,legal,cost.trans (s _ w).2.2,h⟩⟩

/-- The positive direction chooses the cost coefficient and starting
scale separately per action. No uniform coefficient, common
observation alphabet, or preassembled upstream circuit is assumed. -/
theorem collect (ready : Ready F a) (rel : Origin.reliable D.toTM L)
    (localPay : ∀ i∈jobs D.toTM L, ∃ b m : ℕ,
      ∀ x, m≤n F x → single (atPacket F x) (F.phase x) i (b*n F x)) :
    ∃ m, ∀ x, m≤n F x → wins F x := by
  by_contra! h
  obtain ⟨i,key,p⟩ := beyond_linear ready rel h
  obtain ⟨b,m,g⟩ := localPay i key
  obtain ⟨x,l,bad⟩ := p b m
  exact bad (g x l)

variable {dom body : Language} {size : Bits → ℕ}
def links (F : Family D X) (dom body : Language) (size : Bits → ℕ) :=
  ∀ x, Bridge.Link dom body size (F.packet x) D (2*n F x+3)
    (F.deadline x) (F.start x) (F.state x)

theorem packets (ready : Ready F a) (rel : Origin.reliable D.toTM L)
    (h : links F dom body size)
    (localPay : ∀ i∈jobs D.toTM L, ∃ b m : ℕ, ∀ x, m≤n F x →
      single (atPacket F x) (F.phase x) i (b*n F x)) :
    ∃ m, ∀ x, m≤n F x → Original dom size body (F.packet x) := by
  obtain ⟨m,t⟩ := collect ready rel localPay
  refine ⟨m,fun x big => ?_⟩
  obtain ⟨_,_,_,ok⟩ := Staged.original (P:=atPacket F x) (h x) (t x big)
  exact ok

theorem pinned_on_no (ready : Ready F a) (rel : Origin.reliable D.toTM L)
    (h : links F dom body size)
    (many : frequent (n F) (fun x => ¬Original dom size body (F.packet x))) :
    ∃ i∈jobs D.toTM L, ∀ b : ℕ, frequent (n F)
      (fun x => ¬single (atPacket F x) (F.phase x) i (b*n F x)) := by
  apply beyond_linear ready rel
  intro k
  obtain ⟨x,l,w⟩ := many k
  refine ⟨x,l,fun good => ?_⟩
  obtain ⟨_,_,_,ok⟩ := Staged.original (P:=atPacket F x) (h x) good
  exact w ok

end
end CoastlineQ.Quant.Scale
#print axioms CoastlineQ.Quant.Scale.fixed_job
#print axioms CoastlineQ.Quant.Scale.collect
#print axioms CoastlineQ.Quant.Scale.pinned_on_no

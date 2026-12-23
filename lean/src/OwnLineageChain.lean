import OwnLineageRow

/-! Age zero is the root. Row i is the incoming KEEP from node i+1
to node i. Both distinguished cells have the same address and row
history. The other premises carry their own support at one less depth. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

structure Chain (P : Packet) (S : Set Bits) (t h : ℕ) (a : Addr) (n : Node P) where
  node : ℕ → Node P
  log : ℕ → Row P
  root : node 0=n
  fits : ∀ i≤min t h, NativeFits P.w (t-i) (node i).ctrl a
  support : ∀ i≤min t h, (node i).key (t-i) a∈layer P S (h-i)
  edge : ∀ i<min t h, Kept P S (t-(i+1)) (h-(i+1)) a (log i) ∧
    (log i).pre=node (i+1) ∧ (log i).post a=node i

variable {P : Packet} {S : Set Bits} {n : Node P} {a : Addr} {t h : ℕ}

private def head {α : Type} (x : α) (u : ℕ → α) : ℕ → α
 | 0 => x
 | i+1 => u i

private def empty (f : NativeFits P.w t n.ctrl a)
    (s : n.key t a∈layer P S h) (e : min t h=0) : Chain P S t h a n where
  node _ := n
  log _ := ⟨[],n.ctrl,fun _ => Γ.blank⟩
  root := rfl
  fits := by
    intro i l
    obtain rfl : i=0 := by omega
    exact f
  support := by
    intro i l
    obtain rfl : i=0 := by omega
    exact s
  edge := by intro i l; omega

/-- Only the time and address fields at the requested node, and the
state-number width, are needed for a chain of min(t,h) steps. -/
theorem chain (width : P.D.w<P.w) (fit : NativeFits P.w t n.ctrl a)
    (s : n.key t a∈layer P S h) : Nonempty (Chain P S t h a n) := by
  induction h generalizing t n with
  | zero => exact ⟨empty fit s (by omega)⟩
  | succ h ih =>
    cases t with
    | zero => exact ⟨empty fit s (by omega)⟩
    | succ t =>
      obtain ⟨r,k,next⟩ := peel width fit s
      obtain ⟨u⟩ := ih (n:=r.pre) (t:=t) (Early.oldFits k.dec).1 k.pair
      refine ⟨⟨head n u.node,head r u.log,rfl,?_,?_,?_⟩⟩
      · intro i l
        cases i with
        | zero => exact fit
        | succ i =>
          rw [head,Nat.succ_sub_succ]
          exact u.fits i (by omega)
      · intro i l
        cases i with
        | zero => exact s
        | succ i =>
          rw [head,Nat.succ_sub_succ,Nat.succ_sub_succ]
          exact u.support i (by omega)
      intro i l
      cases i with
      | zero =>
        simp only [head]
        exact ⟨k,u.root.symm,next⟩
      | succ i =>
        simp only [head,Nat.succ_sub_succ]
        exact u.edge i (by omega)

namespace Chain
variable (C : Chain P S t h a n)

theorem accepted (base : closed P (view P S)) (i : ℕ) (l : i≤min t h) :
    (C.node i).key (t-i) a∈S :=
  descend base _ (C.support _ l)

theorem init (width : P.D.w<P.w) (clock : P.d<2^P.w) (deep : t<h) :
    Seed P a (C.node t) := by
  have le : t≤min t h := by omega
  have f := C.fits t le
  have s := C.support t le
  rw [Nat.sub_self] at f s
  rw [show h-t=h-t-1+1 by omega] at s
  exact seed width clock f s

theorem adjacent (i : ℕ) (l : i<min t h) :
    t-(i+1)+1=t-i ∧ h-(i+1)+1=h-i ∧
    query P.D P.w (t-i) (Staged.after P (C.log i).ctrl (C.log i).old)
      a (Staged.contents P (C.log i).ctrl a (C.log i).old)=(C.node i).key (t-i) a := by
  obtain ⟨_,_,next⟩ := C.edge i l
  refine ⟨by omega,by omega,?_⟩
  rw [←next,Row.post,Node.key]
  simp only [query,typedInvHeader,Stop.project,Stop.clipBits]

/-- Every required distinct pair uses this very row's single old
valuation. Support for a different pair need not use the same older
rows as the chosen two-slot chain. -/
theorem premises (i : ℕ) (l : i<min t h)
    (u : Finset (Fin (2+2))) (e : u∈omittedPairs 2)
    (dist : distinctB (fun j => extendAddr (C.log i).ctrl a (keepSelector u e j))=true) :
    query P.D P.w (t-(i+1)) (C.log i).ctrl
      (fun j => extendAddr (C.log i).ctrl a (keepSelector u e j))
      (fun j => (C.log i).old (keepSelector u e j)) ∈ layer P S (h-(i+1)) :=
  (C.edge _ l).1.all _ e dist

end Chain
end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.chain
#print axioms CoastlineQ.Own.Lineage.Chain.init
#print axioms CoastlineQ.Own.Lineage.Chain.premises

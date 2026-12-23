import QuartetPressure

/-! Equal pair histograms really give a permutation of individual row indices. None is required to work elsewhere. Every valid choice, including a tie-breaking choice, is covered by the price identity. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {u' v' : Window}
def matchesOn (F : Family) (u v : Window) (i j : ℕ) (m : Equiv.Perm Four) :=
  ∀ s, F v (m s) i = F u s i ∧ F v (m s) j=F u s j

theorem label_count (x y : Obs) (p : Bool × Bool) :
    Fintype.card {i // (x i,y i)=p}=joint x y p.1 p.2 := by
  rw [Fintype.card_subtype,←event]
  simp only [ev,Prod.ext_iff]

theorem pairing (h : histogram F u' i j=histogram F v' i j) :
    ∃ m, matchesOn F u' v' i j m := by
  let f := fun s => (F u' s i,F u' s j)
  let g := fun s => (F v' s i,F v' s j)
  have q (p : Bool × Bool) : Fintype.card {a // f a=p}=Fintype.card {a // g a=p} :=
    (label_count (pick F u' i) (pick F u' j) p).trans
      ((congrFun (congrFun h p.1) p.2).trans
        (label_count (pick F v' i) (pick F v' j) p).symm)
  let e := fun p => Fintype.equivOfCardEq (q p)
  refine ⟨Equiv.ofFiberEquiv e,fun s => ?_⟩
  have u : g (Equiv.ofFiberEquiv e s)=f s := Equiv.ofFiberEquiv_map e s
  exact ⟨congrArg Prod.fst u,congrArg Prod.snd u⟩

structure Routes (F : Family) (j : ℕ) where
  enter : Key → Equiv.Perm Four
  hand : Key → Equiv.Perm Four
  exit : Key → Equiv.Perm Four
  branch : Key → Equiv.Perm Four
  fromCore : ∀ p, matchesOn F hub (left j p) 0 1 (enter p)
  overH : ∀ p, matchesOn F (left j p) (right j p) 0 (gateH j p) (hand p)
  toCore : ∀ p, matchesOn F (right j p) hub 0 2 (exit p)
  overY : ∀ p, matchesOn F (right j p) (last j p) 2 (gateH j p) (branch p)

theorem routing (g : j<Tandem.span z) (h : Local z F) : Nonempty (Routes F j) := by
  have k (p : Key) := relabel g h p (show 0<2 by decide)
  have final (p : Key) : histogram F (right j p) 2 (gateH j p) =
      histogram F (last j p) 2 (gateH j p) :=
    h.common _ _ ((window g p).2.2.2 0 (by decide)) (window g p).2.2.1 2
      (by simp [marks,last,rightAt]) (gateH j p) (by simp [marks,last,rightAt])
  choose a x using fun p => pairing (k p).1.symm
  choose b y using fun p => pairing (k p).2.1.symm
  choose c u using fun p => pairing (k p).2.2
  choose d v using fun p => pairing (final p)
  exact ⟨a,b,c,d,x,y,u,v⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet

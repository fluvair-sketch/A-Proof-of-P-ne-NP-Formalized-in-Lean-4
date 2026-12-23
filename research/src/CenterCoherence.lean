import CenterAnswer
import ArmResult

/-! Where exactly does the centre lose sufficiency? Identical
raw witness relations at the same width imply identical maxima.
Agreement on the decision alone can coexist with different maxima. -/
namespace KnotRoundTrip.Next.Center
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Built Public candidate best ports)
open Register (Gate)
open scoped Classical
noncomputable section
variable {R : Language} {g : W → W}

def samePeaks (R : Language) :=
  ∀ m x y, legal R m x → legal R m y → x.length=y.length → ∀ a,
    (best x a ↔ best y a)
def sameWitnesses (R : Language) :=
  ∀ m x y, legal R m x → legal R m y → x.length=y.length → ∀ w,
    (ThreeSAT.Witness x w ↔ ThreeSAT.Witness y w)

theorem inherited (h : sameWitnesses R) : samePeaks R := by
  intro m x y p q l a
  have e : Shores.span x=Shores.span y := by rw [Shores.span,Shores.span,l]
  have t (w : W) : candidate x w ↔ candidate y w := by
    rw [candidate,candidate,Thread.verifies,Thread.verifies,
        Shores.repeated,Shores.repeated,e,h m x y p q l]
  simp only [best,t]

theorem iff_names (R : Language) : ¬different R ↔ samePeaks R := by
  constructor
  · intro no
    have go {m x y : W} (p : legal R m x) (q : legal R m y) (l : x.length=y.length)
        {a} (v : best x a) : best y a := by
      have e : Shores.span x=Shores.span y := by rw [Shores.span,Shores.span,l]
      exact Classical.byContradiction fun t => no ⟨m,y,a,q,
        Thread.allowed.mpr (v.1.1.trans e),t,x,p,v⟩
    exact fun _ _ _ p q l _ => ⟨go p q l,go q p l.symm⟩
  rintro h ⟨m,x,a,p,u,n,y,q,t⟩
  have e := (Thread.allowed.mp u).symm.trans t.1.1
  unfold Shores.span at e
  exact n ((h m y x q p (by omega) a).mp t)

theorem one_iff (b : ∀ x, Built x (g x)) (r : R∈NP) (e : P=NP) :
    (∃ D, Public D ∧ safe g R D ∧ ∀ m x, legal R m x → cost g D m x=1) ↔ samePeaks R := by
  rw [←iff_names]
  constructor
  · rintro ⟨D,_,s,h⟩ diff
    obtain ⟨m,x,p,t⟩ := (robust b).1.mp diff D s
    rw [h m x p] at t;omega
  intro n
  have s := honest b R
  refine ⟨_,uniform r e,s,fun m x q => ?_⟩
  have lt : ¬3≤cost g (issued R) m x := by
    intro t
    obtain ⟨a,v,u,h⟩ := (raw b s q).mp t
    exact n ⟨m,x,a,q,v,u,of_decide_eq_true h⟩
  have h : cost g (issued R) m x=1+2*(Plain.discarded x (g x) (issued R m)).card :=
    Plain.amount (b x) _
  omega

theorem yes_case {m : W} (v : m∈SAT.language) :
    (∀ i, Twin.text m i∈ThreeSAT.language) ∧
    (∀ a, ThreeSAT.Witness (Twin.text m false) a → ThreeSAT.Witness (Twin.text m true) a) ∧
    (∃ w, ThreeSAT.Witness (Twin.text m true) w ∧ ¬ThreeSAT.Witness (Twin.text m false) w) := by
  obtain ⟨w,t⟩ := Twin.extend v true
  exact ⟨fun i => (Twin.same_answer m i).mpr v,fun _ => Twin.relax,
    _,t,fun p => Twin.fixed m ⟨_,p,rfl⟩⟩

theorem separation_of_notions :
    consistent Twin.paths ThreeSAT.language ∧ overlap Twin.paths ∧
    ¬samePeaks Twin.paths ∧ ¬sameWitnesses Twin.paths := by
  have yes : ([]:W)∈SAT.language := ⟨[],rfl,[],rfl⟩
  obtain ⟨a,l,_⟩ := Thread.max_unique (Twin.text [] false)
  obtain ⟨h,r,_⟩ := Thread.max_unique (Twin.text [] true)
  have c := Twin.order yes l r
  have none : ¬best (Twin.text [] true) a := fun p => not_lt_of_ge (p.2 h r.1) c.1
  have cross : overlap Twin.paths := ⟨[],_,a,Twin.arm [] true,c.2.1,none,_,Twin.arm [] false,l⟩
  have ne : ¬samePeaks Twin.paths := fun p =>
    none ((p [] _ _ (Twin.arm [] false) (Twin.arm [] true)
      (by rw [Twin.length,Twin.length]) a).mp l)
  exact ⟨agrees twin_truth,cross,ne,mt inherited ne⟩
end
end KnotRoundTrip.Next.Center

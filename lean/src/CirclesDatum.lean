import CirclesProof

/-! Preserve a freely chosen equality label through the real
five-literal split and the finite-width trim. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}

def located (s : Label m) (a : TotalAssignment) := ∀ j : Fin m, a (node j+6)=s j

theorem name (s : Label m) :
    ∃ a, CNF.evalTotal a (core (challenge (panel m true)))=true ∧
      a 3=true ∧ a 2=true ∧ located s a := by
  let φ := challenge (panel m true)
  let b : TotalAssignment := fun i => if i<6 then true else seed s (i-6)
  have t : TapeCuts.skip 6 b=seed s := by funext i;simp [TapeCuts.skip,b]
  have p : CNF.evalTotal (seed s) φ=true := by rw [show φ=matrix m true from recover _ _];exact solves _
  have r : CNF.evalTotal b (Expand.family φ)=true :=
    (Expand.test _ _).mpr fun _ _ => t.symm ▸ p
  have f : ∀ c∈Expand.family φ, ∀ l∈c, Lit.var l<Expand.start φ := by
    intro c h l u
    have n := ((Clause.var_le_maxVar u).trans (CNF.clause_maxVar_le_maxVar h)).trans
      (CNF.maxVar_le_encode_length _)
    unfold Expand.start;omega
  obtain ⟨a,e,q⟩ := CNF.exists_evalTotal_to3Aux_internal _ _ b f r
  refine ⟨_,q,e 3 (by unfold Expand.start;omega),e 2 (by unfold Expand.start;omega),fun j => ?_⟩
  rw [e _ (challenge_bound j)]
  exact (congrFun t (node j)).trans (named s j).1

theorem prepare (s : Label m) : ∃ a, datum (panel m true) a ∧ located s a := by
  let z := panel m true
  obtain ⟨x,v,o,p,u⟩ := name s
  let b := Fold.set x true true true true true
  have k : Expand.valid true z b := Fold.suffix p o v true true true (by simp [Square.rule])
  let c := join z (Overall.best z) b
  let a := Chambers.trim (width (Expand.form true z)) c
  have h : vertex (Expand.form true z) a :=
    Chambers.full (Expand.combine (highest (clean_at _ _)) k (fun _ _ _ _ => rfl))
  have e (i : ℕ) (t : i+N z<L z) : inside z a i=b i :=
    (show a (i+N z)=c (i+N z) from ite_eq_left (by rw [Fold.aligned];exact t)).trans
      (Expand.joins z _ b i)
  have r := Fold.room z
  obtain ⟨l,g⟩ := (Fold.exactly _ _ _).mp h
  refine ⟨inside z a,⟨(e 2 (by omega)).trans rfl,(e 3 (by omega)).trans rfl,
    g.2.1.2.2.2,fun i => l (i+N z)⟩,fun j => ?_⟩
  have q : node j+6+N z<L z := by
    change node j+6+N (panel m true)<L (panel m true)
    rw [count];exact room _
  rw [e _ q]
  have d : b (node j+6)=x (node j+6) := by
    have f (i) (q : 6≤ i) : b i=x i := by unfold b Fold.set;split_ifs <;> first | rfl | omega
    exact f _ (by omega)
  exact d.trans (u j)

theorem copy (h : p∈cube (Expand.form true (panel m true))) (c : corner p a)
    (x : a (2+N (panel m true))=true) (y : a (1+N (panel m true))=true)
    (j : Fin m) : a (pos m j)=a (pos m j+1) := by
  let z := panel m true
  have g := Fold.corner_data h c
  have k := Expand.test (challenge z) (inside z a)
  have w := CNF.evalTotal_to3Aux_sound_internal (inside z a)
    (Expand.start (challenge z)) (Expand.family (challenge z)) g.2.1.2.2.2
  have f := k.mp w (g.2.1.2.1 y) x
  rw [show challenge z=matrix m true from recover _ _] at f
  have r := ((matrix_iff _ _ _).mp f).1 j j.isLt
  change a (node j+6+N (panel m true))=a (node j+1+6+N (panel m true)) at r
  rw [count,show node j+1+6+size m=pos m j+1 by unfold pos;omega] at r
  exact r

theorem pinned (h : p∈cube (Expand.form true (panel m true)))
    (c : Fold.cross (panel m true) p) (j : Fin m) :
    p (pos m j)=0 ∨ p (pos m j)=1 := by
  have x : p (2+N (panel m true))≠0 := c.1
  have y : p (1+N (panel m true))≠0 := c.2
  have a := copy h (corner_of p (fun _ => True)) (by simp [co,x]) (by simp [co,y]) j
  have u (i : ℕ) (t : i=1 ∨ i=2) : i+N (panel m true)≠pos m j := by rw [count,pos];omega
  have v := copy h (corner_of p (fun i => i≠pos m j))
    (by simp [co,x,u 2 (.inr rfl)]) (by simp [co,y,u 1 (.inl rfl)]) j
  by_cases e : p (pos m j)=0
  · exact .inl e
  simp [co,e] at a v
  simp [a] at v;exact .inr v
end
end KnotRoundTrip.Next.Overall.Circles

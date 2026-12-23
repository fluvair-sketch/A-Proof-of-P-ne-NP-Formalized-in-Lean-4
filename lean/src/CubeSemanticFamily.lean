import CubeSemanticOrbit

/-! Quantifier order. The response and selector programs precede every
choice of owner machine and every length. Neither the core, the late
time, the exceptional addresses nor the history is advice. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own Feedback.Native FinalWeave.Cube Drop
open scoped Classical
noncomputable section
variable {p x y z c d : W} {q : Polynomial ℕ} {F R H : W → W}
variable {j pad : ℕ} {M : TM j}

def ready (H : W → W) :=
  ∀ (E j : ℕ) (M : TM j) (x : Qualified M) (b : Port.Board E),
    0<E → Port.Origin M x b → (∃ c, Cube.Fault b.page c (H b.page)) ∧ late b.page (H b.page)

theorem distinct (no : p∉Shore.Q) (dom : p∈Shore.dom)
    (first : Aliases.init p x) (l : x.length=Shore.width p) (b : Cube.Fault p d z) :
    ¬same p x z := by
  intro k
  have e : x=z := (b.2.2 x l).mp (mt (k d b.1).mp ((b.2.2 _ b.2.1).mpr rfl))
  have r : z∈CoastlineQ.Own.Cube.forcedSet p :=
    CoastlineQ.Own.Cube.member.mpr (Cube.compulsory b)
  exact Cube.init_outside dom no first (e.symm ▸ r)

def scene (M : TM j) (pad : ℕ) (q : Polynomial ℕ) (F H R : W → W) :=
  let p := Shore.page M pad
  Shore.real M pad ∧ p∉Shore.Q ∧ (∃ T, Core p T) ∧
    Orbit p F H R ∧ late p (H p) ∧
    ∃ C G : RawCircuit, ∀ T, Core p T →
      ∃ x y, Head.Meeting M pad T x y C G ∧ H p∈T ∧ x≠H p ∧ y≠H p ∧
        (∀ u, Head.home M pad u → conflict M pad T x y (H p) u q F R) ∧
        Aliases.eqRow p x (defend R p (left F p)) ∧
        Head.uses (Select.packet M pad) y ∧
        Shore.H p (T∪Head.names M pad) (T.card-2)

set_option maxHeartbeats 1200000 in
theorem same_page (h : Contract q) (f : gives F) (a : Crossing.contest R)
    (run : Shore.real M pad) (large : 131072≤(Shore.page M pad).length)
    (d : W) (forced : Cube.Fault (Shore.page M pad) d (H (Shore.page M pad)))
    (later : late (Shore.page M pad) (H (Shore.page M pad))) :
    scene M pad q F H R := by
  let p := Shore.page M pad
  have dom : p∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  have no : p∉Shore.Q := Shore.no run
  obtain ⟨T₀,core⟩ := Cube.core_exists dom no
  obtain ⟨C,G,all⟩ := Head.find run large
  obtain ⟨_,_,e⟩ := all _ core
  have auto := Head.actual M pad
  have name := primary e.low auto
  have diff := distinct no dom (Head.spelling auto).1 (Head.size auto) forced
  have cycle := orbit dom no f a name forced diff
  refine ⟨run,no,⟨T₀,core⟩,cycle,later,C,G,fun T k => ?_⟩
  obtain ⟨x,y,u⟩ := all T k
  have root := (Cube.compulsory forced).2 T k
  have dx : x≠H p := fun eq => distinct no dom (Head.spelling u.head).1
    (Head.size u.head) forced (by rw [eq];exact refl _ _)
  have dy : y≠H p := fun eq => earlier u.edge (eq.symm ▸ later)
  have wide : 2≤T.card := Finset.one_lt_card.mpr ⟨x,u.left,y,u.right,u.different⟩
  have th := (reported dom no f a name).2.2.2
  have key : Head.home M pad (defend R p (left F p)) :=
    (u.low.2 _).mp (mt (th C.encode u.low.1.2).mpr ((u.low.2 _).mpr auto))
  exact ⟨x,y,u,root,dx,dy,fun _ v => contact u v root dx dy (solo forced) f a h,
    Head.same u.head key,u.edge,Head.persists u.low k wide⟩

def familyAt (q : Polynomial ℕ) (F H R : W → W) :=
  ∀ (j : ℕ) (M : TM j), fast M → ∃ N, ∀ n≥N,
    (Cylinder.block M n).card*2^Cylinder.overhead M=(2:ℕ)^n ∧
    ∀ p∈Cylinder.block M n, ∃ pad, Shore.page M pad=p ∧ scene M pad q F H R

set_option maxHeartbeats 1300000 in
theorem many (h : Contract q) (f : gives F) (a : Crossing.contest R) (active : ready H) :
    familyAt q F H R := by
  rintro j M ⟨d,t,decision,time⟩
  obtain ⟨K,pos,N,pages⟩ := Needle.dense M decision time
  refine ⟨max N (max 131072 (K*2)),fun n big => ?_⟩
  obtain ⟨mass,all⟩ := pages n (by omega)
  refine ⟨mass,fun p inside => ?_⟩
  obtain ⟨len,no,x,atP,wall⟩ := all p inside
  have eq : Shore.page M x.val=p := atP
  have price : K*2^1≤(length M x)^3 :=
    (show K*2^1≤n by omega).trans (len.symm.trans_le
      (show p.length≤(length M x)^3 from (congrArg List.length atP).symm.trans_le
        (Nat.le_self_pow (by decide) _)))
  obtain ⟨b,real⟩ := Port.choose M x wall pos price
  have u : b.page=Shore.page M x.val := real.1
  have lateOne := active 1 _ M x b (by decide) real
  rw [u] at lateOne
  obtain ⟨⟨z,v⟩,l⟩ := lateOne
  exact ⟨x.val,eq,same_page h f a x.property (by rw [eq,len];omega) z v l⟩

theorem joint (collapse : Complexity.P=Complexity.NP) :
    ∃ q F H R, Contract q ∧ F∈FP ∧ gives F ∧ H∈FP ∧ ready H ∧ R∈FP ∧
      Crossing.contest R ∧ left F∈FP ∧ right F H∈FP ∧ answer F H∈FP ∧
      (fun w => tick (answer F H) R (pairFst w) (pairSnd w))∈FP ∧
      (∃ j, ∃ M : TM j, fast M) ∧ familyAt q F H R := by
  obtain ⟨q,h⟩ := Shore.contract
  obtain ⟨F,fp,f⟩ := uniform collapse
  obtain ⟨j,M,t,d,K,R,run,clock,_,_,rp,a⟩ := Needle.collapse collapse
  obtain ⟨H,hp,z⟩ := choose_late collapse rp a
  obtain ⟨l,r,b⟩ := cost fp hp
  exact ⟨q,F,H,R,h,fp,f,hp,z,rp,a,l,r,b,tick_fp b rp,⟨j,M,d,t,run,clock⟩,many h f a z⟩

end
end KnotRoundTrip.Next.Saturation.Semantic

import CheckedMenu

/-! # A point selected before the programs

H(D) is defined using the original P compactification. The sets removed
are the success domains of genuine FP computations, not separate probes
on two components of an input. D need not itself be decidable.
-/
namespace NoRepair
open CheckedMenu OnePoint LivePairs Filter Topology
open scoped Classical
noncomputable section

def active (D : Set Query) := {q | q ∈ D ∧ yes q}
def win (a : Program) := {q | good a q}

def hard (D : Set Query) (z : Point) :=
  z ∈ side (active D) ∧ ∀ a, z ∉ side (win a)

theorem closed (D : Set Query) : IsClosed {z | hard D z} := by
  have e : {z | hard D z} = side (active D) ∩ ⋂ a : Program, side {q | ¬good a q} := by
    ext z;constructor
    · rintro ⟨p,notin⟩
      refine ⟨p,Set.mem_iInter.mpr fun a => ?_⟩
      have sub : active D ⊆ win a ∪ {q | ¬good a q} := fun q _ => em (good a q)
      have alt := closure_mono (Set.image_mono (f:=profile) sub) p
      rw [Set.image_union,closure_union] at alt
      exact alt.resolve_left (notin a)
    · rintro ⟨p,bad⟩;refine ⟨p,fun a ok => ?_⟩
      obtain ⟨k,reads⟩ := level a
      obtain ⟨q,hq,x⟩ := LimitPoint.recover entry (win a) ok k
      obtain ⟨r,hr,y⟩ := LimitPoint.recover entry {q | ¬good a q} (Set.mem_iInter.mp bad a) k
      exact hr ((reads q r (x.trans y.symm)).mp hq)
  rw [e];exact isClosed_closure.inter (isClosed_iInter fun _ => isClosed_closure)

theorem away {D : Set Query} {z : Point} (h : hard D z) (s : Finset Program) :
    ∃ k, ∀ q, profile q k=z k → miss s q := by
  have one (a : Program) : ∃ k, ∀ q, profile q k=z k → ¬good a q := by
    obtain ⟨k,r⟩ := level a
    obtain ⟨p,hp,e⟩ := LimitPoint.recover entry _ h.1 k
    refine ⟨k,fun q eq yesQ => h.2 a (Orbit.close_side _ fun j => ?_)⟩
    obtain ⟨x,_,same⟩ := realize h.1 (max j k)
    exact ⟨x,(r q x (eq.trans (same k (le_max_right _ _)).symm)).mp yesQ,
      fun i hi => same i (hi.trans (le_max_left _ _))⟩
  choose k fixed using one
  let m := s.sup k
  obtain ⟨p,_,near⟩ := realize h.1 m
  refine ⟨m,fun q eq a mem => fixed a q ?_⟩
  have le : k a ≤ m := Finset.le_sup (f:=k) mem
  exact (refines _ _ le q p (eq.trans (near m le_rfl).symm)).trans (near _ le)

theorem nearby {D : Set Query} {z : Point} (h : hard D z) (s : Finset Program) (i : ℕ) :
    ∃ q ∈ D, yes q ∧ miss s q ∧ Orbit.Close i q z := by
  obtain ⟨k,g⟩ := away h s
  obtain ⟨q,⟨inD,live⟩,near⟩ := realize h.1 (max i k)
  exact ⟨q,inD,live,g q (near k (le_max_right _ _)),fun j hj => near _ (hj.trans (le_max_left _ _))⟩

theorem not_standard {D : Set Query} {z : Point} (h : hard D z) (q : Query) : profile q ≠ z := by
  intro eq;subst z
  obtain ⟨k,fixed⟩ := FiniteSplit.isolate q
  obtain ⟨p,hp,e⟩ := LimitPoint.recover entry _ h.1 k
  have a : p=q := fixed p ((entry_eq _ _ _).mp e)
  subst p
  obtain ⟨f,ok⟩ := hardwire q hp.2
  exact h.2 f (subset_closure ⟨q,ok,rfl⟩)

/-- Stabilize the entire public profile with one ultrafilter. -/
theorem stabilize {I : Type} (U : Ultrafilter I) (x : I → Query) :
    ∃ z : Point, Tendsto (fun i => profile (x i)) U (𝓝 z) := by
  have coord (k : ℕ) : ∃ b ∈ Set.range (entry k), ∀ᶠ i in U, profile (x i) k=b := by
    apply (Ultrafilter.eventually_exists_mem_iff (f:=U)
      (P:=fun b i => profile (x i) k=b) (OnePoint.finite k)).mp
    exact Eventually.of_forall fun i => ⟨_,⟨x i,rfl⟩,rfl⟩
  choose z _ yesAt using coord
  exact ⟨z,tendsto_pi_nhds.mpr fun k => tendsto_nhds_of_eventually_eq (yesAt k)⟩

theorem exchange (D : Set Query) :
    (∀ f, ∃ q ∈ D, yes q ∧ ¬good f q) ↔ ∃ z, hard D z := by
  rw [CheckedMenu.finite]
  constructor
  · intro fail
    choose q inD live ignored using fail
    obtain ⟨U,le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Program))
    obtain ⟨z,c⟩ := stabilize U q
    refine ⟨z,mem_closure_of_tendsto c ?_,fun a works => ?_⟩
    · exact Eventually.of_forall fun s => ⟨_,⟨inD s,live s⟩,rfl⟩
    · obtain ⟨k,g⟩ := level a
      obtain ⟨y,hy,ey⟩ := LimitPoint.recover entry _ works k
      have hit := (c.apply_nhds k) (isOpen_discrete ({z k} : Set ℕ) |>.mem_nhds (Set.mem_singleton _))
      obtain ⟨s,ha,same⟩ := (((eventually_finset_mem_atTop a).filter_mono le).and hit).exists
      exact ignored s a ha ((g _ y (Eq.trans same ey.symm)).mpr hy)
  · rintro ⟨z,h⟩ s
    obtain ⟨q,inD,yesQ,batch,_⟩ := nearby h s 0
    exact ⟨q,inD,yesQ,batch⟩

theorem r1 : PNP.ArithmeticTransfer.SourceTransfer ↔ ∃ z, hard Set.univ z := by
  rw [← exchange,CheckedMenu.r1];simp
end
end NoRepair

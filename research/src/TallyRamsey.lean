import TallyRelative

/-! Both implications at one explicit class boundary. The construction
of the homogeneous support uses P ≠ NP only when instantiated with
a specific ordinary NP-complete language assumed to be hard.
No ordinary separation is proved here. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
open Sparse (oracle sep hard robust ramsey hits)
open OracleControl (det nondet probe changes)
open Spot.Ordered (obstruction)

theorem infinite : unary.Infinite := by
  apply (Sparse.infinite_iff _).mpr
  intro n
  exact ⟨ones (n+1),⟨n+1,rfl⟩,by simp [ones]⟩

theorem direct {S : Language} (p : S⊆unary) : probe (oracle S)∈det (oracle S) := by
  have f : (fun x : W => ones (x.length+1))∈FP :=
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).mem_FP
  refine OracleControl.join _ f fun x => ?_
  change oracle S (ones (x.length+1))=true ↔ changes (oracle S) x.length
  refine ⟨fun v => ⟨ones x.length,List.length_replicate,?_⟩,?_⟩
  · rwa [show true::ones x.length = ones (x.length+1) by simp [ones,List.replicate_succ]]
  rintro ⟨u,m,v⟩
  have t : (true::u)∈S := of_decide_eq_true v
  obtain ⟨n,d⟩ := p t
  have a := congrArg List.length d
  rw [ones,List.length_replicate,List.length_cons,m] at a
  rw [←a,d];exact v

theorem reflected (t : hits sep) : P≠NP := by
  intro e
  obtain ⟨S,p,_,z⟩ := t unary infinite
  exact z (on_tally e p)

theorem spectrum :
    (P≠NP ↔ robust sep) ∧
    (P≠NP ↔ ramsey sep) ∧
    (P≠NP ↔ hits sep) ∧
    (P=NP ↔ ∀ S⊆unary, det (oracle S)=nondet (oracle S)) ∧
    (P=NP ↔ ∃ H : Language, H.Infinite ∧
      ∀ S⊆H, S.Infinite → det (oracle S)=nondet (oracle S)) := by
  have strong : P≠NP → robust sep := fun h => (Sparse.converse h).1
  have mid : P≠NP → ramsey sep := fun h => (Sparse.converse h).2
  have z : P≠NP → hits sep := Sparse.weak ∘ mid
  refine ⟨⟨strong,reflected ∘ Sparse.weak ∘ Sparse.stem⟩,⟨mid,reflected ∘ Sparse.weak⟩,
    ⟨z,reflected⟩,⟨fun e _ p => on_tally e p,?_⟩,
    ⟨fun e => ⟨_,infinite,fun _ p _ => on_tally e p⟩,?_⟩⟩
  · intro a;by_contra h
    obtain ⟨S,t,_,p⟩ := z h _ infinite
    exact p (a S t)
  rintro ⟨H,g,k⟩
  by_contra h
  obtain ⟨S,t,v,p⟩ := z h H g
  exact p (k S t v)

theorem weaker_target_fails :
    ¬hits (fun S => probe (oracle S)∉det (oracle S)) := by
  intro h
  obtain ⟨S,p,_,z⟩ := h unary infinite
  exact z (direct p)

/-- An arbitrary finite test window can always be extended both ways.
By contrast, when only unary words remain eligible, separating even
one subset is equivalent to the entire open problem. -/
theorem entry :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ramsey sep) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔
      ∃ S⊆unary, S.Infinite ∧ sep S) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔
      ∃ S⊆unary, S.Infinite ∧ hard obstruction S) ∧
    (∀ S⊆unary, probe (oracle S)∈det (oracle S)) ∧
    ¬hits (fun S => probe (oracle S)∉det (oracle S)) := by
  have e := BarrierRoundTrip.Positive.Lap.r1_strength
  refine ⟨e.trans spectrum.2.1,?_,?_,fun _ p => direct p,weaker_target_fails⟩
  · refine e.trans ⟨fun n => spectrum.2.2.1.mp n _ infinite,?_⟩
    rintro ⟨S,p,_,h⟩ n;exact h (on_tally n p)
  refine ⟨fun t => Sparse.weak (Sparse.stem (Sparse.obstruction_strength.1.mp t)) _ infinite,?_⟩
  rintro ⟨S,_,_,h⟩
  exact e.mpr (Sparse.obstruction_strength.2.2.mpr ⟨S,h⟩)

end
end KnotRoundTrip.Next.Tally

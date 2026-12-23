import VLAnchorEndpoint

/-!
A stronger control. Retain only rows with an explicit strictly earlier
verified candidate. The same fixed FP map now answers every retained
query, for arbitrary inputs, without needing to recognize a source family.
The test is still sensitive to the discrepancy of the full witness rows.
-/
namespace VerifierLift.Known
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open VerifierLift.Orbit
open Source (Word)
open Loop (live H Prow name indicator)
open Shores (span)
variable {x y a w : Word} {f : Word → Word}

def earlier (a : Word) : Word := [true,false,false]++a.drop 3
def reply (z : Word) := earlier (pairSnd z)
def eligible (y a : Word) := live y a ∧ H y a (earlier a)
def A (y a w : Word) := eligible y a ∧ H y a w
def B (y a w : Word) := eligible y a ∧ Prow y (earlier a) w
def question : Language := {z | ∃ w, A (pairFst z) (pairSnd z) w}

theorem early_fp {v : Word → Word} (h : v ∈ FP) :
    (fun z => earlier (v z)) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (drop_mem_FP h (UnaryFn.const 3))

theorem public_fp : reply ∈ FP := early_fp pairSnd_mem_FP

theorem use_fp {u v : Word → Word} (hu : u ∈ FP) (hv : v ∈ FP) :
    FPPred (fun z => eligible (u z) (v z)) :=
  (Loop.live_fp hu hv).and (Loop.hp_fp hu hv (early_fp hv)).1

theorem yesA (y a : Word) : (∃ w, A y a w) ↔ eligible y a :=
  ⟨by rintro ⟨_,h,_⟩;exact h,fun h => ⟨earlier a,h,h.2⟩⟩

theorem yesB (y a : Word) : (∃ w, B y a w) ↔ eligible y a :=
  ⟨by rintro ⟨_,h,_⟩;exact h,fun h => ⟨earlier a,h,Loop.explicit h.2.1⟩⟩

theorem decision : question ∈ P :=
  FPPred.mem_P ((use_fp pairFst_mem_FP pairSnd_mem_FP).of_iff
    (fun _ => (yesA _ _).symm))

theorem verify {u v t : Word → Word} (hu : u ∈ FP) (hv : v ∈ FP) (ht : t ∈ FP) :
    FPPred (fun z => A (u z) (v z) (t z)) ∧ FPPred (fun z => B (u z) (v z) (t z)) :=
  ⟨(use_fp hu hv).and (Loop.hp_fp hu hv ht).1,
    (use_fp hu hv).and (Loop.hp_fp hu (early_fp hv) ht).2⟩

theorem answer (y a : Word) (h : eligible y a) :
    A y a (reply (pair y a)) ∧ B y a (reply (pair y a)) := by
  rw [reply,pairSnd_pair]
  exact ⟨⟨h,h.2⟩,⟨h,Loop.explicit h.2.1⟩⟩

theorem common_width (y a : Word) :
    optimum (A y a) = optimum (B y a) ∧
    (eligible y a → optimum (A y a)=20) ∧ (¬eligible y a → optimum (A y a)=19) := by
  simp only [optimum,flag,yesA,yesB]
  by_cases h : eligible y a <;> simp [h]

/-- Rows unconnected to this P question are set to zero on both sides. -/
def keep (y : Word) (i : Loop.SlotX y) := eligible y (Loop.decode y i)
def restricted (f : Word → Word) (y : Word) :=
  Matrix.of fun i j => if keep y i then Loop.errors f y i j else 0
def debt (f : Word → Word) (y : Word) := (restricted f y).rank
def panel (f : Word → Word) (y : Word) : Tensor (Loop.Wire y) Pencil.Tri :=
  Pencil.encode (Loop.Guard y) (restricted f y)

theorem selected (f : Word → Word) (h : eligible y a) (w : Word) (hw : w.length=span y) :
    restricted f y (name y a) (name y w) =
      indicator (Prow y (f (pair y a)) w) - indicator (H y a w) := by
  have k : keep y (name y a) := by rw [keep,Loop.undo h.1.1.1];exact h
  rw [restricted,Matrix.of_apply,ite_eq_left k,Loop.charged_entries f h.1.1.1 hw]

theorem thin (f : Word → Word) (y : Word) (i j : Loop.SlotX y) :
    Thin (restricted f y i j) := by
  rw [restricted,Matrix.of_apply]
  split
  · exact Loop.thin_errors _ _ _ _
  · exact Or.inl rfl

theorem mask_dual (f : Word → Word) (y : Word) : Slender (restricted f y) := by
  apply (Loop.profile y).slender
  intro i
  by_cases e : keep y i
  · obtain ⟨u,v,t⟩ := Loop.as_edges f y i
    refine ⟨u,v,fun z => ?_⟩
    have eq : restricted f y i=Loop.errors f y i := by
      funext j;rw [restricted,Matrix.of_apply,ite_eq_left e]
    rw [← t z]
    change dotProduct (restricted f y i) z = dotProduct (Loop.errors f y i) z
    rw [eq]
  · refine ⟨i,some i,fun z => ?_⟩
    simp [Matrix.mulVec,dotProduct,restricted,e]

theorem values (f : Word → Word) (y : Word) :
    (panel f y Pencil.c).rank=Loop.baseCost y ∧
    IsLeast {k | Width (panel f y) k} (Loop.baseCost y+debt f y) ∧
    IsLeast {k | Pay (panel f y) (Loop.precision y) k}
      (Loop.precision y*(Loop.baseCost y+debt f y)) := by
  have v := Pencil.exact_ranks (D:=Loop.Guard y) (mask_dual f y) (thin f y)
  have h := v.2 _ (Loop.sufficient y)
  rw [← Loop.area]
  exact ⟨(Pencil.unipotent _).2,v.1,h⟩

theorem zero {f : Word → Word} (h : Loop.debt f y=0) : debt f y=0 := by
  rw [Loop.debt,DefectBill.zero_rank] at h
  rw [debt,DefectBill.zero_rank]
  ext i j
  simp [restricted,h]

end
end VerifierLift.Known

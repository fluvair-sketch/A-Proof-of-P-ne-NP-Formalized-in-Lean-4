import KnotPivots
import VLResiduePeak

/-! Original arithmetic price of keeping simultaneous error-free
residue classes for the *same* two-history shear of the link table.
All estimates for Book are unconditional in the source. -/
namespace KnotRoundTrip.Cost
open VerifierLift VerifierLift.Known VerifierLift.Residue
open PNP Replay BarrierRoundTrip Complexity
open KnotRoundTrip.Pivots
open Source (Word)
open scoped Classical
noncomputable section
variable {f : Word → Word} {y : Word} {b q : ℕ}

def restrictTo (f : Word → Word) (T : Finset Word) (z : Word) :=
  if pairSnd z ∈ T then f z else Loop.perm (pairFst z) (pairSnd z)

theorem preserves (ok : correct f) (T : Finset Word) : correct (restrictTo f T) := by
  intro x a h
  rw [restrictTo,pairFst_pair,pairSnd_pair]
  split
  · exact ok _ _ h
  · exact perfect _ _ h

theorem losses (f : Word → Word) (T : Finset Word) (y : Word) :
    missed (restrictTo f T) y=missed f y ∩ T := by
  ext a
  rw [Finset.mem_inter,Pivots.mem,Pivots.mem,restrictTo,pairFst_pair,pairSnd_pair]
  by_cases m : a∈T <;> simp [m]

theorem row_cut (f : Word → Word) (y : Word) (T : Finset Word) (i j : Loop.SlotX y) :
    restricted (restrictTo f T) y i j =
      if Loop.decode y i ∈ T then restricted f y i j else 0 := by
  by_cases h : Loop.inside y i ∧ Loop.inside y j
  · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := h
    rw [restricted,Matrix.of_apply,Loop.charged_entries _ ha hw,restrictTo,
      pairFst_pair,pairSnd_pair,Loop.undo ha,restricted,Matrix.of_apply,Loop.charged_entries _ ha hw]
    by_cases e : a∈T
    · rw [ite_eq_left e,ite_eq_left e]
    · rw [ite_eq_right e,ite_eq_right e,Loop.row];simp
  · simp [restricted,Loop.errors,Loop.square,h]

/-- Mathematical choice of a set of rows. No uniform algorithm is
asserted for identifying the missed rows. -/
theorem trim (ok : correct f) (y : Word) (b : ℕ) :
    ∃ T ⊆ missed f y,
      (restricted (restrictTo f T) y).rank=(missed f y).card-b ∧
      (restricted f y-restricted (restrictTo f T) y).rank≤b := by
  let S := missed f y
  obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq (s:=S) (n:=S.card-b) (Nat.sub_le _ _)
  let U := S \ T
  have complement : restricted f y-restricted (restrictTo f T) y =
      restricted (restrictTo f U) y := by
    ext i j
    rw [Matrix.sub_apply,row_cut,row_cut]
    by_cases on' : Loop.decode y i ∈ T
    · have no : Loop.decode y i ∉ U := fun h => (Finset.mem_sdiff.mp h).2 on'
      rw [ite_eq_left on',ite_eq_right no,sub_self]
    rw [ite_eq_right on',sub_zero]
    by_cases hit : Loop.decode y i ∈ S
    · rw [ite_eq_left (show Loop.decode y i ∈ U from Finset.mem_sdiff.mpr ⟨hit,on'⟩)]
    have zero : restricted f y i j=0 := by
      by_cases h : Loop.inside y i ∧ Loop.inside y j
      · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := h
        rw [Loop.undo ha] at hit
        by_cases e : eligible y a
        · have same : f (pair y a)=Loop.perm y a :=
            Classical.byContradiction fun ne => hit (Pivots.mem.mpr ⟨e,ne⟩)
          rw [selected f e w hw,same,Loop.row,sub_self]
        have no : ¬keep y (Loop.name y a) := by rw [keep,Loop.undo ha];exact e
        simp [restricted,no]
      · simp [restricted,Loop.errors,Loop.square,h]
    rw [zero];simp
  have eq (V : Finset Word) (s : V ⊆ S) :
      (restricted (restrictTo f V) y).rank=V.card := by
    change debt _ _=_
    rw [price (preserves ok _),losses,Finset.inter_eq_right.mpr s]
  refine ⟨T,sub,(eq _ sub).trans sz,?_⟩
  rw [complement,eq U Finset.sdiff_subset,show U=S \ T from rfl,
    Finset.card_sdiff_of_subset sub,sz]
  omega

def ports (y : Word) : Slot (Loop.power y) ≃ Loop.Wire y :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Loop.area];rfl)

def delta (f : Word → Word) (y : Word) := Residue.pack (ports y) (restricted f y)

def history (f : Word → Word) (y : Word) : Run (Loop.power y) :=
  ⟨⟨1,fun _ => 1⟩,⟨1,fun _ => 1+delta f y⟩⟩

theorem slices (f : Word → Word) (y : Word) :
    (history f y).F=(panel f y Pencil.a).submatrix (ports y) (ports y) ∧
    (history f y).Zhat=(panel f y Pencil.c).submatrix (ports y) (ports y) ∧
    DefectBill.change (history f y)=delta f y := by
  have a : (history f y).F=1 := by
    change (∑ _ : Fin 1,(1 : Square (Loop.power y)))=1
    rw [Fin.sum_univ_one]
  have c : (history f y).Zhat=1+delta f y := by
    change (∑ _ : Fin 1,(1+delta f y))=_
    rw [Fin.sum_univ_one]
  rw [DefectBill.change,a,c,add_sub_cancel_left]
  refine ⟨?_,?_,rfl⟩
  · rw [Known.panel,(Pencil.marks _).1]
    ext i j; simp [Matrix.one_apply,(ports y).injective.eq_iff]
  · change _ = (1+Pencil.twist (Loop.Guard y) (restricted f y)).submatrix _ _
    ext i j
    simp [delta,Residue.pack,Matrix.one_apply,(ports y).injective.eq_iff]

theorem dual (f : Word → Word) (y : Word) :
    Lattice.Dual (restricted f y) (Fin (debt f y)) 1 := by
  obtain ⟨ix,V,h,sm⟩ := mask_dual f y
  exact ⟨ix,V,h,fun i j => Lattice.coeff_of_thin (sm i j)⟩

theorem floor (ok : correct f) (v : Book (Loop.power y)) (same : v.run=history f y)
    (hq : Loop.power y+1 ≤ q) (a : Accurate v q) (h : Retains v q b) :
    q*(2^(Loop.power y)+((missed f y).card-b)) ≤ v.total q := by
  have e : DefectBill.change v.run=delta f y := by rw [same,(slices f y).2.2]
  rw [← price ok,← Fintype.card_fin (debt f y)]
  apply Residue.lower v _ _ _ hq a h
  · rw [e]; exact (Residue.square (ports y) (restricted f y)).1
  · rw [e]; exact clear_pack (ports y) (thin f y)
  · rw [e]; exact extract_pack (ports y) (dual f y)

theorem sharp (ok : correct f) (y : Word) (b : ℕ) :
    ∃ u : Book (Loop.power y), u.run=history f y ∧
      u.first.L=0 ∧ u.second.L=0 ∧ u.first.G= -u.second.G ∧ u.second.G.rank≤b ∧
      ∀ q, Accurate u q ∧ Retains u q b ∧
        u.first.price q=q*2^(Loop.power y) ∧
        u.second.price q=q*((missed f y).card-b) ∧
        u.total q=q*(2^(Loop.power y)+((missed f y).card-b)) := by
  obtain ⟨T,_,rank,cap⟩ := trim ok y b
  let D := delta (restrictTo f T) y
  have h : (DefectBill.change (history f y)-D).rank ≤ b := by
    unfold D
    rw [(slices f y).2.2,delta,delta,pack_sub,(Residue.square _ _).2]
    exact cap
  have r : D.rank=(missed f y).card-b :=
    (Residue.square (ports y) _).2.trans rank
  obtain ⟨u,s,l,t,g,m,c⟩ := attainable (history f y) D
    (Residue.square (ports y) _).1 (clear_pack _ (thin _ _))
    (by rw [(slices f y).2.2];exact clear_pack (ports y) (thin f y)) h
  refine ⟨u,s,l,t,by rw [g,m],by rwa [m],fun q => ?_⟩
  simpa only [r] using c q

theorem original (s : Weaving.Supply) (ok : correct f) (hq : Loop.power y+1 ≤ q) :
    IsGreatest {z | ∃ u : ArithmeticTransfer.Joint s (Shores.span y+1),
      u.run=history f y ∧ u.precise q ∧ u.charge q=q*2^(Loop.power y) ∧
      Nat.card (shared q u.toBook)=z}
      (2^(q*(2^(Loop.power y)-(Link.pairing (restricted f y)).rank/2))) ∧
    ∀ b, IsLeast {p | ∃ u : ArithmeticTransfer.Joint s (Shores.span y+1),
      u.run=history f y ∧ u.precise q ∧ Retains u.toBook q b ∧ u.charge q=p}
      (q*(2^(Loop.power y)+((Link.pairing (restricted f y)).rank/2-b))) := by
  have rank : (Link.pairing (restricted f y)).rank/2 = (missed f y).card := by
    rw [(linking ok y).1];omega
  rw [rank]
  have both' := thin_peak (history f y) (ports y) (restricted f y)
    (slices f y).2.2 (thin f y) (mask_dual f y) hq
  change Residue.both _ _ (debt f y) at both'
  rw [price ok] at both'
  obtain ⟨⟨u,h,a,p,e⟩,max'⟩ := both'
  constructor
  · refine ⟨⟨LapPrice.joint s u,h,a,p,e⟩,?_⟩
    rintro z ⟨v,hv,av,pv,ev⟩
    exact max' ⟨v.toBook,hv,av,pv,ev⟩
  intro b
  obtain ⟨v,hv,_,_,_,_,c⟩ := sharp ok y b
  obtain ⟨good,keep,_,_,cost⟩ := c q
  refine ⟨⟨LapPrice.joint s v,hv,good,keep,cost⟩,?_⟩
  rintro p ⟨u,a,acc,l,rfl⟩
  exact floor ok u.toBook a hq acc l

end
end KnotRoundTrip.Cost

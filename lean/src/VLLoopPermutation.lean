import VLLoopBase

/-!
Within each fixed source the entire witness rows are permuted, with
multiplicity. On noncandidates the matching is the identity. Every
real candidate maps to its predecessor. The all-zero address wraps
to the largest candidate.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Thread (candidate)
open Source (Word)
variable {x a b u v : Word}

def Match (x a b : Word) :=
  (candidate x a ∧ candidate x b ∧ ∀ w, H x a w ↔ Prow x b w) ∨
  (¬candidate x a ∧ b=a)

theorem same (h : Match x a b) : ∀ w, H x a w ↔ Prow x b w := by
  rcases h with h|⟨no,rfl⟩
  · exact h.2.2
  · have ne : b≠root x := fun e => no (e.symm ▸ base x)
    intro w
    simp [H,Prow,ne,no]

theorem maps (h : Match x a b) : candidate x a ↔ candidate x b := by
  rcases h with h|⟨_,rfl⟩
  · exact iff_of_true h.1 h.2.1
  · rfl

theorem outside (h : Match x a b) (n : ¬candidate x a) : b=a :=
  (h.resolve_left (fun t => n t.1)).2

theorem row_exists (x a : Word) : ∃ b, Match x a b := by
  by_cases ha : candidate x a
  · let K := (key x).filter fun w => w=root x ∨ H x a w
    have mem (w) : w ∈ K ↔ candidate x w ∧ (w=root x ∨ H x a w) := by
      rw [show K = (key x).filter _ from rfl,Finset.mem_filter,key_mem]
    have ne : K.Nonempty := ⟨_,(mem _).mpr ⟨base x,Or.inl rfl⟩⟩
    let b := K.max' ne
    have top := (mem b).mp (Finset.max'_mem K ne)
    refine ⟨b,Or.inl ⟨ha,top.1,fun w => ?_⟩⟩
    constructor
    · intro h
      exact ⟨h.1,top.1,Finset.le_max' _ _ ((mem _).mpr ⟨h.1.1,Or.inr h⟩)⟩
    · rintro ⟨hw,_,le⟩
      rcases top.2 with z|⟨_,e|⟨_,lt⟩⟩
      · exact (not_lt_of_ge (le.trans_eq z) (above hw)).elim
      · exact ⟨hw,Or.inl e⟩
      · exact ⟨hw,Or.inr ⟨ha,le.trans_lt lt⟩⟩
  · exact ⟨a,Or.inr ⟨ha,rfl⟩⟩

theorem H_sep (ha : candidate x a) (hb : candidate x b) (lt : a < b) : H x a ≠ H x b := by
  intro eq
  by_cases z : a=root x
  · have pos : live x b := ⟨hb,fun e => (lt.ne (z.trans e.symm))⟩
    have win : H x a b := ⟨pos,Or.inl z⟩
    rw [eq] at win
    exact lt_irrefl _ (win.2.resolve_left pos.2).2
  · have win : H x b a := ⟨⟨ha,z⟩,Or.inr ⟨hb,lt⟩⟩
    rw [← eq] at win
    exact lt_irrefl _ (win.2.resolve_left z).2

theorem P_sep (ha : candidate x a) (hb : candidate x b) (lt : a < b) :
    Prow x a ≠ Prow x b := by
  intro eq
  have pos : live x b := ⟨hb,fun e => not_lt_of_ge (e.trans_le (lowest ha)) lt⟩
  have win := explicit pos
  rw [← eq] at win
  exact (not_lt_of_ge win.2.2) lt

theorem unique_out (h : Match x a b) (e : Match x a v) : b=v := by
  by_cases ha : candidate x a
  · have eq : Prow x b = Prow x v := funext fun w =>
      propext ((same h w).symm.trans (same e w))
    have hb := (maps h).mp ha
    have hv := (maps e).mp ha
    exact le_antisymm (le_of_not_gt (fun lt => P_sep hv hb lt eq.symm))
      (le_of_not_gt (fun lt => P_sep hb hv lt eq))
  exact (outside h ha).trans (outside e ha).symm

theorem unique_in (h : Match x a b) (e : Match x u b) : a=u := by
  by_cases hb : candidate x b
  · have eq : H x a = H x u := funext fun w => propext ((same h w).trans (same e w).symm)
    have ha := (maps h).mpr hb
    have hu := (maps e).mpr hb
    exact le_antisymm (le_of_not_gt (fun lt => H_sep hu ha lt eq.symm))
      (le_of_not_gt (fun lt => H_sep ha hu lt eq))
  exact (outside h (mt (maps h).mp hb)).symm.trans (outside e (mt (maps e).mp hb))

def move (x a : Word) := (row_exists x a).choose
theorem matched (x a : Word) : Match x a (move x a) := (row_exists x a).choose_spec

theorem preserves (h : Match x a b) : b.length=a.length := by
  rcases h with ⟨ha,hb,_⟩|⟨_,rfl⟩
  · exact hb.1.trans ha.1.symm
  · rfl

theorem bijective (x : Word) : Function.Bijective (move x) := by
  have inj : Function.Injective (move x) := by
    intro u v eq
    exact unique_in (matched x u) (eq.symm ▸ matched x v)
  let f : ↥(key x) → ↥(key x) := fun i =>
    ⟨move x i.val,key_mem.mpr ((maps (matched _ _)).mp (key_mem.mp i.property))⟩
  have localInj : Function.Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  refine ⟨inj,fun v => ?_⟩
  by_cases hv : candidate x v
  · obtain ⟨a,e⟩ := localInj.bijective_of_finite.2 ⟨v,key_mem.mpr hv⟩
    exact ⟨a.val,congrArg Subtype.val e⟩
  exact ⟨v,outside (matched x v) hv⟩

def perm (x : Word) : Equiv.Perm Word := Equiv.ofBijective (move x) (bijective x)

theorem match_perm (x a : Word) : Match x a (perm x a) := matched _ _
theorem row (x a : Word) : H x a = Prow x (perm x a) :=
  funext fun w => propext (same (match_perm _ _) w)

theorem inverse_row (x a : Word) : Prow x a = H x ((perm x).symm a) := by
  rw [row,Equiv.apply_symm_apply]

theorem wrap (x : Word) : Thread.best x (perm x (root x)) := by
  have h := match_perm x (root x)
  have good := (maps h).mp (base x)
  refine ⟨good,fun w hw => ?_⟩
  by_cases e : w=root x
  · exact e.trans_le (lowest good)
  · exact ((same h w).mp (H_base.mpr ⟨hw,e⟩)).2.2

theorem predecessor (h : live x a) :
    perm x a < a ∧ ∀ w, candidate x w → w < a → w ≤ perm x a := by
  have movable := match_perm x a
  have c := (maps movable).mp h.1
  constructor
  · by_cases e : perm x a = root x
    · exact e.trans_lt (above h)
    · have step := (same movable _).mpr (explicit ⟨c,e⟩)
      exact (step.2.resolve_left h.2).2
  · intro w hw lt
    by_cases z : w=root x
    · exact z.trans_le (lowest c)
    · exact ((same movable w).mp ⟨⟨hw,z⟩,Or.inr ⟨h.1,lt⟩⟩).2.2

theorem reaches_root (ha : candidate x a) : ∃ n : ℕ, (perm x)^[n] a = root x := by
  let S := (key x).filter fun b => ∃ n : ℕ, (perm x)^[n] a = b
  have ne : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨key_mem.mpr ha,0,rfl⟩⟩
  let b := S.min' ne
  obtain ⟨hb,n,en⟩ := Finset.mem_filter.mp (show b ∈ S from Finset.min'_mem S ne)
  have cb := key_mem.mp hb
  by_cases same : b=root x
  · exact ⟨n,en.trans same⟩
  have next : perm x b ∈ S :=
    Finset.mem_filter.mpr ⟨key_mem.mpr ((maps (match_perm _ _)).mp cb),
      n+1,by rw [Function.iterate_succ_apply',en]⟩
  exact (not_lt_of_ge (Finset.min'_le S _ next) (predecessor ⟨cb,same⟩).1).elim

end
end VerifierLift.Loop

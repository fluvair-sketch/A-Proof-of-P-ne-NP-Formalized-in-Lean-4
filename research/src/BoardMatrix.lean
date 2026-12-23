import HierarchyCollapse
import SecondExchange.Transport

/-! A bounded quantifier matrix for the actual SecondExchange squares.
The original level k is fixed before an input arrives. Rows are whole
public records, not an oracle giving individual membership bits. -/
namespace BarrierRoundTrip.Board
open Complexity
open LivePairs (Query yes view)
open FixedTests (packed)
open SecondExchange (Slot Panel Square cell obs wire Legal Below Together)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

abbrev W := List Bool
abbrev I := Slot 7
abbrev Grid := Panel 7
abbrev Proofs := I → W
abbrev Index := (I × I) ⊕ I
abbrev width := Fintype.card Index
def num : Index ≃ Fin width := Fintype.equivFin Index

def root (x : W) : Query := (pairFst x,pairSnd x)
theorem original (q : Query) : root (packed q) = q := by
  simp [root,packed,pairFst_pair,pairSnd_pair]

def geometry (k : ℕ) (q : Query) (B : Grid) : Prop :=
  (∀ i, Legal q (B i)) ∧ Together k q B ∧ (∀ i, Function.Injective (B i)) ∧
  ∀ i j t, view k (cell q B i t) = view k (cell q B j t)

def diagonal (q : Query) (B : Grid) (w : Proofs) :=
  ∀ i, Follow.Ext (cell q B i i) (w i)

def off (q : Query) (B : Grid) (v : W) :=
  ∀ i j, j=i ∨ ¬Follow.Ext (cell q B i j) v

/-- One joint certificate, with exactly 64 prefixes and 8 witnesses. -/
def entries (B : Grid) (w : Proofs) : Index → W
  | .inl (i,j) => B i j
  | .inr i => w i

def encode (B : Grid) (w : Proofs) : W :=
  SecondExchange.code width (fun t => entries B w (num.symm t))

def get (i : Index) : W → W := (SecondExchange.read_code_fp (num i)).choose
theorem get_fp (i : Index) : get i ∈ FP := (SecondExchange.read_code_fp (num i)).choose_spec.1
theorem recover (B : Grid) (w : Proofs) (i : Index) :
    get i (encode B w) = entries B w i := by
  unfold get encode
  rw [(SecondExchange.read_code_fp (num i)).choose_spec.2,Equiv.symm_apply_apply]

def grid (z : W) : Grid := fun i j => get (.inl (i,j)) z
def cert (z : W) : Proofs := fun i => get (.inr i) z

theorem decoded (B : Grid) (w : Proofs) :
    grid (encode B w) = B ∧ cert (encode B w) = w :=
  ⟨funext fun i => funext fun j => recover B w (.inl (i,j)),funext fun i => recover B w (.inr i)⟩

/-- Total decoders may read a malformed certificate. Every accepted
decoding still has to obey all legality and SAT tests. The input itself
must be a canonical pair. -/
def matrix (k : ℕ) (x z v : W) : Prop :=
  packed (root x) = x ∧ geometry k (root x) (grid z) ∧
  diagonal (root x) (grid z) (cert z) ∧ off (root x) (grid z) v

def check (k : ℕ) : Language := {t | matrix k
  (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t)}

theorem check_pair (k : ℕ) (x z v : W) :
    pair (pair x z) v ∈ check k ↔ matrix k x z v := by
  simp only [check,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

private theorem all_fp {T : Type} [Fintype T] {p : W → T → Prop}
    (h : ∀ i, FPPred (fun z => p z i)) : FPPred (fun z => ∀ i, p z i) := by
  suffices ∀ s : Finset T, FPPred (fun z => ∀ i ∈ s, p z i) from
    (this Finset.univ).of_iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (FPPred.const True).of_iff fun _ => by simp
  | @insert i s _ ih => exact ((h i).and ih).of_iff fun _ => by simp

theorem eq_fp {a b : W → W} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => a z = b z) := by
  have short : ∀ z, (Cobham.eqFlag (a z) (b z)).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag (a z) (b z) with h|h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP ha hb) short (fun s => s=[true])).of_iff
    fun z => Cobham.eqFlag_eq_true_iff (a z) (b z)

theorem prefix_fp {a b : W → W} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => a z <+: b z) :=
  (eq_fp ha (take_mem_FP hb (UnaryFn.length ha))).of_iff fun _ => List.prefix_iff_eq_take.symm

theorem ext_fp {x a w : W → W} (hx : x ∈ FP) (ha : a ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => Follow.Ext (x z,a z) (w z)) := by
  have read : FPPred (fun t => t ∈ pairLang SAT.ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  exact ((read.comp (mem_FP_pair hx hw)).and (prefix_fp ha hw)).of_iff
    fun z => and_congr (mem_pairLang_pair _ _ _) Iff.rfl

theorem sig_fp (k : ℕ) {a b : W → W} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => signature k (a z) = signature k (b z)) := by
  let R := fun z (s : ↥(Palette.pool k)) =>
    ¬signature k (a z) = s.val ∨ signature k (b z) = s.val
  have read (s : ↥(Palette.pool k)) := FixedTests.read k (fun v => v=s.val)
  have H : FPPred (fun z => ∀ s, R z s) :=
    all_fp fun s => ((read s).comp ha).not.or ((read s).comp hb)
  apply H.of_iff
  intro z
  constructor
  · intro ok
    exact ((ok ⟨_,Palette.reported k (a z)⟩).resolve_left (not_not.mpr rfl)).symm
  · intro e s
    exact or_iff_not_imp_left.mpr fun n => e.symm.trans (not_not.mp n)

theorem legal_fp {x p : W → W} (hx : x ∈ FP) (hp : p ∈ FP)
    (a : W → SecondExchange.Board 7) (ha : ∀ i, (fun z => a z i) ∈ FP) :
    FPPred (fun z => Legal (x z,p z) (a z)) := by
  have cap := FPPred.le (UnaryFn.length (ha none)) ((UnaryFn.length hx).add (UnaryFn.const 1))
  have each (i : I) := (prefix_fp hp (ha i)).and
    ((FPPred.le (UnaryFn.length (ha i)) (UnaryFn.length (ha none))).and
      (FPPred.le (UnaryFn.length (ha none)) (UnaryFn.length (ha i))))
  have all := all_fp (p:=fun z i => p z <+: a z i ∧ (a z i).length ≤ (a z none).length ∧
    (a z none).length ≤ (a z i).length) each
  apply (cap.and all).of_iff
  intro z
  constructor
  · rintro ⟨bound,h⟩
    exact ⟨_,bound,fun i => ⟨(h i).1,le_antisymm (h i).2.1 (h i).2.2⟩⟩
  · rintro ⟨n,bound,h⟩
    exact ⟨(h none).2.trans_le bound,fun i =>
      ⟨(h i).1,((h i).2.trans (h none).2.symm).le,((h none).2.trans (h i).2.symm).le⟩⟩

theorem geometry_fp (k : ℕ) {x p : W → W} (hx : x ∈ FP) (hp : p ∈ FP)
    (B : W → Grid) (hb : ∀ i j, (fun z => B z i j) ∈ FP) :
    FPPred (fun z => geometry k (x z,p z) (B z)) := by
  have wire_fp (i : I) : (fun z => wire (pair (x z) (p z)) (B z i)) ∈ FP :=
    mem_FP_pair (mem_FP_pair hx hp) (mem_FP_pair (hb i none)
      (SecondExchange.code_fp (fun z j => B z i (some j)) (fun j => hb i (some j))))
  have same : FPPred (fun z => Together k (x z,p z) (B z)) := by
    unfold Together
    exact all_fp fun i => all_fp fun j => sig_fp k (wire_fp i) (wire_fp j)
  have inject : FPPred (fun z => ∀ i, Function.Injective (B z i)) := by
    have aux : FPPred (fun z => ∀ i j l, ¬ B z i j = B z i l ∨ j=l) :=
      all_fp fun i => all_fp fun j => all_fp fun l =>
        (eq_fp (hb i j) (hb i l)).not.or (FPPred.const (j=l))
    exact aux.of_iff fun _ => by simp only [or_iff_not_imp_left,not_not,Function.Injective]
  have columns : FPPred (fun z => ∀ i j t, view k (cell (x z,p z) (B z) i t) =
      view k (cell (x z,p z) (B z) j t)) :=
    all_fp fun i => all_fp fun j => all_fp fun t =>
      sig_fp k (mem_FP_pair hx (hb i t)) (mem_FP_pair hx (hb j t))
  exact (all_fp fun i => legal_fp hx hp (fun z => B z i) (hb i)).and
    (same.and (inject.and columns))

theorem check_P (k : ℕ) : check k ∈ P := by
  let input := fun t : W => pairFst (pairFst t)
  let proof := fun t : W => pairSnd (pairFst t)
  have hi : input ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hw : proof ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hx := mem_FP_comp hi pairFst_mem_FP
  have hp := mem_FP_comp hi pairSnd_mem_FP
  have geom := geometry_fp k hx hp (fun t => grid (proof t))
    (fun i j => mem_FP_comp hw (get_fp (.inl (i,j))))
  have diag : FPPred (fun t => diagonal (root (input t)) (grid (proof t)) (cert (proof t))) := by
    unfold diagonal
    exact all_fp fun i => ext_fp hx (mem_FP_comp hw (get_fp (.inl (i,i))))
      (mem_FP_comp hw (get_fp (.inr i)))
  have no : FPPred (fun t => off (root (input t)) (grid (proof t)) (pairSnd t)) := by
    unfold off
    exact all_fp fun i => all_fp fun j => (FPPred.const (j=i)).or
      (ext_fp hx (mem_FP_comp hw (get_fp (.inl (i,j)))) pairSnd_mem_FP).not
  exact FPPred.mem_P ((eq_fp (mem_FP_pair hx hp) hi).and (geom.and (diag.and no)))

end
end BarrierRoundTrip.Board

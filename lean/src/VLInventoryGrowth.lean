import VLInventoryTags

/-! A polynomial bound on the one-sided excess at one fixed level
already suffices to decide SAT. Conversely each fixed finite box can
always be distinguished at some level. The proof does not assert
that the deficit is nonzero at every level. -/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open Anchor (count count_fp)
variable {k L N B : ℕ} {x : Word}

def tryTag (k : ℕ) (z : Word) :=
  let x := pairFst z
  accept k (q (count x) x (Nat.toBitsLE (count x) (pairSnd z).length))

theorem test_fp (k : ℕ) : FPPred (tryTag k) := by
  have left := mem_FP_comp pairFst_mem_FP Anchor.expand_fp
  have key := toBitsLE_mem_FP (count_fp.comp pairFst_mem_FP) UnaryFn.index
  exact accept_fp k left (fp key)

def scan (k : ℕ) (n : Word → ℕ) (x : Word) :=
  ∀ j<n x, accept k (q (count x) x (Nat.toBitsLE (count x) j))

theorem scan_fp {n : Word → ℕ} (k : ℕ) (hn : UnaryFn n) : FPPred (scan k n) := by
  apply (FPPred.forall_lt hn (test_fp k)).of_iff
  intro w
  simp only [scan,tryTag,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem scan_complete (k : ℕ) (n : Word → ℕ) (sat : x∈SAT.language) : scan k n x :=
  fun _ _ => emulates ((answer x (Nat.length_toBitsLE _ _)).mpr sat) k

def radius (B : ℕ) (x : Word) := (Anchor.expand x).length +1 +B
def trials (p : Polynomial ℕ) (B : ℕ) (x : Word) := p.eval (radius B x)+1

theorem trials_fp (p : Polynomial ℕ) (B : ℕ) : UnaryFn (trials p B) := by
  have r : UnaryFn (radius B) :=
    ((UnaryFn.length Anchor.expand_fp).add (UnaryFn.const 1)).add (UnaryFn.const B)
  have t := (UnaryFn.length (polyRulerFn_mem_FP p r.mem_FP)).add (UnaryFn.const 1)
  exact t.of_eq (fun _ => by simp only [trials,polyRuler_length,List.length_replicate])

theorem scan_sound {p : Polynomial ℕ} (ok : ∀ u, accept k u ↔ related k (radius B x) u)
    (space : trials p B x≤2^count x) (few : defect k (radius B x)≤p.eval (radius B x))
    (h : scan k (trials p B) x) : x∈SAT.language := by
  by_contra no
  have le := lower (k:=k) (L:=radius B x) space x (fun j small =>
    wrong.mpr ⟨(located (Nat.length_toBitsLE _ _)
        (show (Anchor.board (count x) x).length+1 ≤ radius B x from Nat.le_add_right _ _)).1,
      mt (answer x (Nat.length_toBitsLE _ _)).mp no,(ok _).mp (h j small)⟩)
  exact Nat.not_succ_le_self _ (le.trans few)

theorem sparse (k N : ℕ) (p : Polynomial ℕ)
    (few : ∀ L≥N, defect k L≤p.eval L) : P=NP := by
  obtain ⟨B,stable⟩ := stabilizes k
  let test := trials p (N+B)
  have speed : UnaryFn test := trials_fp _ _
  obtain ⟨cut,space⟩ := Anchor.reserve speed
  have short := FPPred.lt (UnaryFn.length id_mem_FP) (UnaryFn.const cut)
  have table := FPPred.of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const cut))
    (L:=cut) (fun _ => List.length_take_le _ _) (fun z => z∈SAT.language)
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply ((short.and table).or (short.not.and (scan_fp k speed))).of_iff
  intro z
  change ((z.length<cut ∧ z.take cut∈SAT.language) ∨
     (¬z.length<cut ∧ scan k test z)) ↔ z∈SAT.language
  constructor
  · rintro (⟨small,h⟩|⟨large,h⟩)
    · rwa [List.take_of_length_le small.le] at h
    · exact scan_sound (k:=k) (B:=N+B) (p:=p)
        (stable _ (by unfold radius;omega)) (space z (by omega))
        (few _ (by unfold radius;omega)) h
  · intro sat
    by_cases h : z.length<cut
    · exact Or.inl ⟨h,by rwa [List.take_of_length_le h.le]⟩
    exact Or.inr ⟨h,scan_complete _ _ sat⟩

def Large := ∀ k, ∀ p : Polynomial ℕ, ∀ N, ∃ L≥N, p.eval L<defect k L

theorem equivalence : Large ↔ P≠NP := by
  constructor
  · intro large eq
    obtain ⟨k,ok⟩ := criterion.2.mp eq
    obtain ⟨L,_,big⟩ := large k 0 0
    rw [ok L] at big
    exact Nat.not_lt_zero _ big
  · intro sep k p N
    by_contra! few
    exact sep (sparse k N p few)

theorem conclusion :
    (∀ L, ∃ k, ∀ h≥k, defect h L=0) ∧
    (∀ k≤2, ∀ B, ∃ L≥B, 2^(2*B)≤defect k L) ∧
    (Large ↔ PNP.ArithmeticTransfer.SourceTransfer) ∧
    ((∃ k, ∃ p : Polynomial ℕ, ∃ N, ∀ L≥N, defect k L ≤ p.eval L) ↔ P=NP) := by
  refine ⟨finite_column,infinitely_many,
    equivalence.trans Positive.Lap.r1_strength.symm,?_,?_⟩
  · rintro ⟨k,p,N,few⟩;exact sparse _ _ _ few
  · intro eq
    obtain ⟨k,h⟩ := criterion.2.mp eq
    exact ⟨k,0,0,fun L _ => by rw [h];exact Nat.zero_le _⟩

end
end VerifierLift.Inventory

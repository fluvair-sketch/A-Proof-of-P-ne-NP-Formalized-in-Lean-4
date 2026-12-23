import KnotMultiplicity

/-! The *original* formula-prefix test in VLOriginalRead. Under the
positive orientation convention the linking table is the negative of
the earlier negative-unit decoder. A nontrivial link here detects a YES
instance even for a correct reader. No failure of that reader follows. -/
namespace KnotRoundTrip.Reader
open VerifierLift VerifierLift.Aligned
open VerifierLift.Lattice (Cube)
open VerifierLift.Source (Word)
open PNP
open scoped Classical
noncomputable section
variable {a : ℕ}

def tag (t : ℕ) (x p : Word) := Aligned.signal t (prefixTest x p)
def diagram (t : ℕ) (x p : Word) := Obstruction.word (tag t x p)
def links (t : ℕ) (x p : Word) := Link.pairing (-(Obstruction.read (diagram t x p)))

theorem extracted (t : ℕ) (x p : Word) : links t x p = Link.pairing (tag t x p) := by
  rw [links,diagram,tag,Multiplicity.integral,neg_neg]

theorem value (t : ℕ) (x p : Word) :
    (tag t x p).rank=if PrefixLanguage.Live x p then gain t (x.length+1) else 0 := by
  have h := (Lattice.exact_box (D:=Fin 0) (pad (prefixTest x p))
    (Finset.univ : Finset (Row t (x.length+1)))).1
  simp only [used,excess,exists_prefix] at h
  exact h

theorem numbers (t : ℕ) (x p : Word) :
    (links t x p).rank =
      2*(if PrefixLanguage.Live x p then gain t (x.length+1) else 0) ∧
    (diagram t x p).length =
      gain t (x.length+1)*((Multiplicity.good (prefixTest x p)).card*2^(2*(x.length+1)+1)) := by
  rw [extracted,Link.pair_rank,value]
  exact ⟨rfl,Multiplicity.total _ _⟩

theorem positive_gain (t a : ℕ) : 0<gain t a :=
  pow_pos (show 0<k t a from (radix t a).2.1) _

theorem linked (t : ℕ) (x p : Word) :
    links t x p≠0 ↔ PrefixLanguage.Live x p := by
  rw [ne_eq,← DefectBill.zero_rank,(numbers _ _ _).1]
  by_cases e : PrefixLanguage.Live x p
  · rw [ite_eq_left e]
    exact iff_of_true (ne_of_gt (Nat.mul_pos (by decide) (positive_gain _ _))) e
  · simp [e]

theorem agreement (t : ℕ) (x p : Word) :
    (links t x p≠0 ↔ drops t x p) ∧
    (links t x p≠0 ↔ ¬Shear.YB (tag t x p)) ∧
    (links t x p≠0 ↔ diagram t x p≠[]) := by
  rw [linked,drop_iff,tag,Corner.flat_iff,exists_prefix,diagram,
    ne_eq,Obstruction.empty_iff,← DefectBill.zero_rank,value]
  by_cases e : PrefixLanguage.Live x p
  · simp [e,(positive_gain t (x.length+1)).ne']
  · simp [e]

theorem signed_entry (t : ℕ) (x p : Word) (h : PrefixLanguage.Live x p) :
    ∃ i j, j≠i ∧ (tag t x p) i j=1 ∧
      (Shear.obstruction (tag t x p) i j=1 ∨ Shear.obstruction (tag t x p) i j= -2) := by
  obtain ⟨i,j,d,v,e⟩ := Corner.visible t _ ((exists_prefix _ _).mpr h)
  refine ⟨i,j,d,v,?_⟩
  unfold tag
  rw [e]
  split <;> simp

theorem optimum (t : ℕ) (x p : Word) :
    let a := x.length+1
    let q := Aligned.bits t a
    let v := prefixTest x p
    score t x p=2^(q*(N t a-(links t x p).rank/2)) ∧
    IsLeast {m | Pay (Aligned.object t v) q m}
      (q*(N t a+(links t x p).rank/2)) := by
  have eq : (links t x p).rank/2=excess t (prefixTest x p) := by
    simp only [(numbers _ _ _).1,excess,exists_prefix];omega
  dsimp only
  rw [eq]
  refine ⟨?_,(Aligned.price _ _).2.2⟩
  simp only [measured,excess,exists_prefix]

def Reads (t : ℕ) (r : Transfer.Reader) : Prop :=
  ∀ x p, r.answers x p=true ↔ links t x p≠0

theorem boundary (t : ℕ) :
    (Nonempty Weaving.Supply ↔ ∃ r, Reads t r) ∧
    (ArithmeticTransfer.SourceTransfer ↔ ∀ r, ¬Reads t r) ∧
    ((∀ r, ¬Reads t r) ↔ Complexity.P≠Complexity.NP) := by
  have e (r) : Reads t r ↔ Aligned.Decoder t r := by
    simp only [Reads,Aligned.Decoder,linked,drop_iff]
  have h := Aligned.interface t
  simp_rw [e]
  exact ⟨h.1,h.2,h.2.symm.trans BarrierRoundTrip.Positive.Lap.r1_strength⟩

/-- The same two source-specific bills, without charging for a new
link sampler. Link rank measures the loss of simultaneous classes. -/
theorem actual (s : Weaving.Supply) (t : ℕ) (x p : Word) :
    let a := x.length+1
    let q := Aligned.bits t a
    let u := BarrierRoundTrip.LapPrice.joint s
      (Residue.fixed (Aligned.history t (prefixTest x p)))
    u.precise q ∧ u.first.price q=q*N t a ∧ u.second.price q=0 ∧
    u.charge q=q*N t a ∧
    Nat.card (Residue.shared q u.toBook)=2^(q*(N t a-(links t x p).rank/2)) ∧
    (s.reader.answers x p=true ↔ links t x p≠0) := by
  have h := Aligned.joined s t (prefixTest x p)
  obtain ⟨_,_,_,ok,l,r,c,num,_⟩ := h
  have eq : (links t x p).rank/2=excess t (prefixTest x p) := by
    simp only [(numbers _ _ _).1,excess,exists_prefix];omega
  dsimp only
  rw [eq]
  exact ⟨ok,l,r,c,num,(s.correct _ _).trans (linked _ _ _).symm⟩

end
end KnotRoundTrip.Reader

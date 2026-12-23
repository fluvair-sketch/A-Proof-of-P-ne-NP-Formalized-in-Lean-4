import KnotCalibration
import VLInventoryEndpoint

/-! A false route to the last quantifier: new links between two
positive rows are abundant even when a shared signature introduces
no new positive decision. Compute and remove that contamination. -/
namespace KnotRoundTrip.Inventory
open VerifierLift.Inventory
open VerifierLift.Source (Word)
open VerifierLift.Orbit (Sq)
open LivePairs (Query yes view)
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable {k L : ℕ}

/-- One unit pair per true relation value. Every column belongs to
one possible row. The unoccupied vertices are kept in the matrix. -/
def matrix (V : I → W → Prop) := Link.pairing (incidence V)

omit [DecidableEq W] in
theorem nil (V : I → W → Prop) : incidence V * incidence V=0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  rintro (t|⟨t,w⟩) _
  · cases i <;> simp [incidence]
  · cases j <;> simp [incidence]

theorem ranks (V : I → W → Prop) :
    (matrix V).rank=2*(liveRows V).card ∧
    Shear.defectRank (incidence V)=(matrix V).rank := by
  rw [matrix,Link.pair_rank,Shear.rank_formula,Shear.obstruction,nil,Matrix.zero_mul,
    sub_zero,(exact_counts V).1]
  exact ⟨rfl,rfl⟩

def base (L : ℕ) := matrix (self L)
def enlargedLink (k L : ℕ) := matrix (shared k L)

omit [Fintype I] [Fintype W] [DecidableEq W] in
theorem centre (V : I → W → Prop) (i : I) :
    (∃ w, matrix V (.inl (.inl i)) (.inr (.inr (i,w)))=1) ↔ ∃ w, V i w := by
  apply exists_congr
  intro w
  change (if i=i ∧ V i w then (1:ℝ) else 0)=1 ↔ V i w
  by_cases h : V i w <;> simp [h]

theorem new_centre (k : ℕ) (i : Row L) :
    ((¬∃ w, base L (.inl (.inl i)) (.inr (.inr (i,w)))=1) ∧
      (∃ w, enlargedLink k L (.inl (.inl i)) (.inr (.inr (i,w)))=1)) ↔
      i.val ∈ missed k L := by
  rw [base,enlargedLink,centre,centre,native,merged,missed,Finset.mem_sdiff,and_comm]

theorem gain (k L : ℕ) :
    (enlargedLink k L).rank=(base L).rank + 2*defect k L := by
  rw [enlargedLink,base,(ranks _).1,(ranks _).1,
    counted (shared k L) (enlarged k L) (Finset.filter_subset _ _) (merged k),
    counted (self L) (positive L) (Finset.filter_subset _ _) native,size,mul_add]

def extra (k L : ℕ) (i : Row L) (z : Col L) := shared k L i z ∧ ¬self L i z
def peer (k L : ℕ) (u : Query) := ∃ v ∈ positive L, view k u=view k v ∧ u≠v
def changed (k L : ℕ) := (domain L).filter (peer k L)
def noise (k L : ℕ) := (positive L).filter (peer k L)

theorem extra_iff (k : ℕ) (i : Row L) :
    (∃ z, extra k L i z) ↔ i.val ∈ changed k L := by
  rw [changed,Finset.mem_filter,and_iff_right i.property]
  constructor
  · rintro ⟨⟨j,w⟩,⟨e,h⟩,no⟩
    exact ⟨j.val,on.mpr ⟨j.property,(yes_iff j).mpr ⟨w,h⟩⟩,e,fun same => no ⟨same,h⟩⟩
  · rintro ⟨u,good,eq,ne⟩
    let j : Row L := ⟨u,(on.mp good).1⟩
    obtain ⟨w,h⟩ := (yes_iff j).mp (on.mp good).2
    exact ⟨(j,w),⟨eq,h⟩,fun s => ne s.1⟩

theorem split (k L : ℕ) : (changed k L).card=defect k L+(noise k L).card := by
  have e : changed k L=missed k L ∪ noise k L := by
    ext i
    rw [changed,Finset.mem_filter,Finset.mem_union,wrong,noise,Finset.mem_filter,on]
    constructor
    · rintro ⟨d,p⟩
      by_cases h : yes i
      · exact .inr ⟨⟨d,h⟩,p⟩
      obtain ⟨v,m,a,_⟩ := p
      exact .inl ⟨d,h,v,m,a⟩
    · rintro (⟨d,no,v,m,a⟩|⟨⟨d,_⟩,p⟩)
      · exact ⟨d,v,m,a,fun eq => no (eq.symm ▸ (on.mp m).2)⟩
      · exact ⟨d,p⟩
  have apart : Disjoint (missed k L) (noise k L) := by
    rw [Finset.disjoint_left]
    intro i bad pos
    exact (wrong.mp bad).2.1 (on.mp (Finset.mem_filter.mp pos).1).2
  rw [e,Finset.card_union_of_disjoint apart,defect]

theorem entries (k L : ℕ) :
    incidence (shared k L)-incidence (self L)=incidence (extra k L) := by
  ext (i|i) (j|⟨j,z⟩)
  · exact sub_self _
  · by_cases same : i=j
    · subst j
      have imp : self L i z → shared k L i z := fun h => ⟨congrArg (view k) h.1,h.2⟩
      by_cases old : self L i z
      · simp [incidence,extra,old,imp old]
      · simp [incidence,extra,old]
    · simp [incidence,same]
  · exact sub_self _
  · exact sub_self _

theorem raw (k L : ℕ) :
    (enlargedLink k L-base L).rank =
    2*defect k L+2*(noise k L).card := by
  have e : enlargedLink k L-base L=matrix (extra k L) := by
    unfold enlargedLink base matrix
    rw [← entries]
    ext (i|i) (j|j) <;> simp [Link.pairing,Matrix.fromBlocks]
  rw [e,(ranks _).1,counted (extra k L) (changed k L) (Finset.filter_subset _ _) (extra_iff k),
    split,mul_add]

def alphabet (k : ℕ) := (LivePairs.small k).toFinset.card

theorem many (k L : ℕ) : (positive L).card ≤ (noise k L).card + alphabet k := by
  let U := positive L \ noise k L
  have inj : Set.InjOn (view k) (U : Set Query) := by
    intro i a j b eq
    by_contra ne
    obtain ⟨yesI,no⟩ := Finset.mem_sdiff.mp a
    have yesJ := (Finset.mem_sdiff.mp b).1
    exact no (Finset.mem_filter.mpr ⟨yesI,j,yesJ,eq,ne⟩)
  have sub : U.image (view k) ⊆ (LivePairs.small k).toFinset := by
    intro s m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact (LivePairs.small _).mem_toFinset.mpr ⟨_,rfl⟩
  have bound : U.card ≤ alphabet k :=
    (Finset.card_image_of_injOn inj).symm.trans_le (Finset.card_le_card sub)
  have sz : U.card=(positive L).card-(noise k L).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  omega

theorem positive_rows (n : ℕ) :
    2^(14*n) ≤ (positive (14*n+1)).card := by
  let x := (Control.exampleCNF n).encode
  have len : x.length=14*n := (Control.examples n).2
  have all (r : ℕ) (w : Word) : CNF.eval (true::w) (Control.exampleCNF r)=true := by
    induction r with
    | zero => rfl
    | succ k ih =>
      rw [show Control.exampleCNF (k+1)=Control.clause::Control.exampleCNF k
        from List.replicate_succ,CNF.eval_cons,ih];rfl
  let a := fun i : Fin (2^(14*n)) => true::VerifierLift.Known.tags (14*n) i
  have ok (i) : (x,a i) ∈ positive (14*n+1) := by
    have s : (a i).length=14*n+1 := by simp [a,VerifierLift.Known.tags]
    have yes' : ThreeSAT.Witness x (a i) :=
      ⟨⟨Control.exampleCNF n,rfl,by rw [s,len],all _ _⟩,(Control.examples n).1 |>
        (Control.bright_iff _).mp |>.2⟩
    exact on.mpr ⟨member.mpr ⟨len.trans_le (Nat.le_succ _),s.le⟩,a i,yes',List.prefix_rfl⟩
  let row := fun i => (⟨(x,a i),ok i⟩ : ↥(positive (14*n+1)))
  have injective : Function.Injective row := by
    intro i j eq
    have e : a i=a j := congrArg (fun q => q.val.2) eq
    exact VerifierLift.Known.distinct (m:=14*n) le_rfl (List.cons.inj e).2
  simpa using Fintype.card_le_of_injective row injective

/-- The difference of the ranks is the target. The rank of the
difference has a large extra term at EVERY fixed level, unconditionally. -/
theorem separation_of_counts (k n : ℕ) :
    (enlargedLink k (14*n+1)).rank=(base (14*n+1)).rank+2*defect k (14*n+1) ∧
    2*defect k (14*n+1)+2*2^(14*n) ≤
      (enlargedLink k (14*n+1)-base (14*n+1)).rank + 2*alphabet k := by
  rw [raw]
  have a := many k (14*n+1)
  have b := positive_rows n
  exact ⟨gain _ _,by omega⟩

theorem gap (k L d : ℕ) : Above k L d ↔
    (base L).rank+2*d < (enlargedLink k L).rank := by
  rw [comparison,gain];omega

theorem endpoint :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ L, (base L).rank < (enlargedLink k L).rank) ∧
    (Complexity.P≠Complexity.NP ↔ ∀ k, ∀ p : Polynomial ℕ, ∀ N, ∃ L≥N,
      (base L).rank+2*p.eval L < (enlargedLink k L).rank) ∧
    (∀ L, ∃ k, ∀ h≥k, (base L).rank=(enlargedLink h L).rank) := by
  have a := target
  simp_rw [gap,show (2:ℕ)*0=0 by decide,add_zero] at a
  refine ⟨a.1,a.2.1,fun L => ?_⟩
  obtain ⟨k,ok⟩ := finite_column L
  exact ⟨k,fun h le => by rw [gain,ok h le];simp⟩

end
end KnotRoundTrip.Inventory

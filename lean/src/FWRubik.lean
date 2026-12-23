import FWTwist
import OwnPortAccess

/-! Stack the actual feedback rings on a single board, keeping all their
input and returned rows. Each stage uses the same two uniform programs.
The accumulated test set is external bookkeeping, never a free TM input. -/
namespace FinalWeave.Cube
open Complexity Complexity.TM
open CoastlineQ.Own CoastlineQ.Own.Port PNP.Replay
open KnotRoundTrip.Next KnotRoundTrip.Next.Feedback.Native
open scoped Classical
noncomputable section

variable {E k : ℕ} (b : Board E) (A R : W → W)

def record (T Z : Finset W) : Prop :=
  ∃ S : Finset W, S ⊆ T ∧
    Feedback.Native.Legal b.page S.toList (offer A b.page S.toList) (defend R b.page) ∧
    ∃ cycle : Feedback.Native.Ring (Shore.width b.page)
        (offer A b.page S.toList) (defend R b.page),
      Twist cycle ∧ cycle.rows ⊆ T ∧ Z=cycle.failures

def stack (k : ℕ) (T : Finset W) (F : List (Finset W)) : Prop :=
  T.card ≤ 4 * Shore.width b.page * k ∧
  (∀ x ∈ T, x.length = Shore.width b.page) ∧
  F.length=k ∧ F.Pairwise Disjoint ∧
  ∀ Z ∈ F, Z.Nonempty ∧ Z ⊆ T ∧ record b A R T Z

variable {A R}
theorem pile (a : chooses A) (c : Crossing.contest R) (no : b.page ∉ Shore.Q)
    (small : 4 * Shore.width b.page * k < 2^E) :
    ∃ T F, stack b A R k T F := by
  induction k with
  | zero => exact ⟨∅,[],by simp [stack]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at small
    obtain ⟨T,F,cap,types,len,pairs,each⟩ := ih (by omega)
    have wide : 0 < Shore.width b.page := by
      rw [Crossing.dim b.valid]
      unfold Coast.Native.trialBitLength
      omega
    have ok : widthOK b.page T.toList := fun x h => types x (Finset.mem_toList.mp h)
    have law := moves b a c no T.toList ok (by rw [Finset.toList_toFinset]; omega)
    obtain ⟨u⟩ := ring law
    have fresh := u.avoids law
    rw [Finset.toList_toFinset] at fresh
    have inc : T ⊆ T ∪ u.rows := Finset.subset_union_left
    have sub : u.rows ⊆ T ∪ u.rows := Finset.subset_union_right
    refine ⟨T ∪ u.rows,u.failures::F,?_,?_,by rw [List.length_cons,len],?_,?_⟩
    · rw [Nat.mul_succ]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add cap u.bound.2.2)
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (types x) (u.proper law x)
    · exact List.pairwise_cons.mpr ⟨fun z hz => fresh.mono_right (each z hz).2.1,pairs⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | past
    · have part : u.failures ⊆ u.rows := Finset.subset_union_right
      exact ⟨u.used.image _,part.trans sub,T,inc,law,u,twist u,sub,rfl⟩
    obtain ⟨nonempty,part,S,old,valid,v,one,rows,eq⟩ := each z past
    exact ⟨nonempty,part.trans inc,S,old.trans inc,valid,v,one,rows.trans inc,eq⟩

/-- With the board and retained rows fixed, direct probing needs exactly
one fewer probe than surviving codes (truncated at zero). -/
theorem direct (c : Crossing.contest R) (T : Finset W) (r : ℕ) :
    (∃ d : Dialogue Bool r 0, ∀ i ∈ live b T,
      d.call (b.codes i).encode = defend R b.page (b.codes i).encode) ↔
      (live b T).card ≤ r+1 := by
  constructor
  · rintro ⟨d,f⟩
    have ok := Dialogue.capacity b (by simp) d (live b T)
      (fun i h => (f i h).trans (b.forced c i))
    simpa using ok
  intro h
  obtain ⟨d,_,f⟩ := b.scan_set (fun _ _ => false) (live b T) r 0 h
  exact ⟨d,fun i u => (f i u).trans (b.forced c i).symm⟩

def Together (A R : W → W) (k : ℕ) : Prop :=
  ∃ (T : Finset W) (F : List (Finset W)),
    stack b A R k T F ∧
    2^E ≤ (live b T).card + T.card ∧
    (let code := Feedback.Native.print A b.page T.toList
     let row := defend R b.page code
     agrees b.page code T.toList ∧ ¬demand b.page code row ∧ row ∉ T) ∧
    (∀ r h : ℕ, ∀ d : Dialogue Bool r h,
      (∀ i ∈ live b T, d.call (b.codes i).encode = defend R b.page (b.codes i).encode) →
      2^E ≤ T.card + 2^h*(r+1)) ∧
    (∃ d : Dialogue Bool ((live b T).card-1) 0, ∀ i ∈ live b T,
      d.call (b.codes i).encode = defend R b.page (b.codes i).encode)

theorem together (a : chooses A) (c : Crossing.contest R) (no : b.page ∉ Shore.Q)
    (small : 4 * Shore.width b.page * k < 2^E) : Together b A R k := by
  obtain ⟨T,F,z⟩ := pile b a c no small
  have typed : widthOK b.page T.toList := fun x h => z.2.1 x (Finset.mem_toList.mp h)
  obtain ⟨ok,_,bad,new⟩ := repair b a c no T.toList typed
    (by rw [Finset.toList_toFinset]; exact lt_of_le_of_lt z.1 small)
  exact ⟨T,F,z,count b T,⟨ok,bad,fun h => new (Finset.mem_toList.mpr h)⟩,
    fun _ _ d h => pressure b T d c h, (direct b c T _).mpr (by omega)⟩

/-- The programs precede the scale, board and requested number of rings. -/
theorem family_grid (collapse : Complexity.P = Complexity.NP) :
    ∃ (j : ℕ) (M : TM j) (J : ℕ) (A R : W → W),
      0 < J ∧ fast M ∧ A ∈ FP ∧ R ∈ FP ∧ chooses A ∧ Crossing.contest R ∧
      ∀ n : ℕ, ∃ (x : Qualified M) (b : Board (3*n)),
        Origin M x b ∧ b.page.length = J*2^n ∧ b.page ∉ Shore.Q ∧
        ∀ k, 4 * Shore.width b.page * k < 2^(3*n) → Together b A R k := by
  obtain ⟨j,M,T,e,K,R,dec,speed,pos,dense,fp,audit⟩ := Needle.collapse collapse
  obtain ⟨J,act,all⟩ := panels M pos dense
  obtain ⟨A,poly,a⟩ := Feedback.Native.uniform collapse
  refine ⟨j,M,J,A,R,act,⟨e,T,dec,speed⟩,poly,fp,a,audit,fun n => ?_⟩
  obtain ⟨x,b,_,size,no,origin⟩ := board M n all
  exact ⟨x,b,origin,size,no,fun _ h => together b a audit no h⟩

end
end FinalWeave.Cube
#print axioms FinalWeave.Cube.family_grid

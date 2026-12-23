import VLEasyReader

/-! Encode candidate hints as tautological clauses of length 14 bits.
The test checks every extracted candidate with the actual verifier.
On the families below no solution bit is used in preparing the hints. -/
namespace VerifierLift.Control
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables VerifierLift.Hybrid
open Parity (F Wire Aff)
open Public (tag tag_ok len_tags read_tag)
variable {L m s q k : ℕ}

def prefixCode (bs : Word) := CNF.encode (bs.map tag)
def label (bs : Word) (φ : CNF) := CNF.encode (bs.map tag ++ φ)

theorem prefix_len (bs : Word) : (prefixCode bs).length = 14*bs.length := Public.len_tags _
theorem joined (bs : Word) (φ : CNF) : label bs φ = prefixCode bs ++ φ.encode :=
  CNF.encode_append _ _
theorem total_len (bs : Word) (φ : CNF) :
    (label bs φ).length = 14*bs.length + φ.encode.length := by
  rw [joined,List.length_append,prefix_len]

theorem exact_label (bs : Word) {φ : CNF} (legal : φ.Is3CNF) :
    CNF.Is3CNF (bs.map tag ++ φ) := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  exact legal c h

theorem witness_iff {φ : CNF} (legal : φ.Is3CNF) (bs w : Word) :
    ThreeSAT.Witness (label bs φ) w ↔
      w.length ≤ (label bs φ).length+1 ∧ CNF.eval w φ = true := by
  have free : CNF.eval w (bs.map tag) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    exact tag_ok w b
  constructor
  · rintro ⟨⟨ψ,eq,len,ok⟩,_⟩
    have e : bs.map tag ++ φ = ψ := CNF.encode_injective eq
    subst ψ
    rw [CNF.eval_append,free,Bool.true_and] at ok
    exact ⟨len,ok⟩
  · rintro ⟨len,ok⟩
    exact ⟨⟨_,rfl,len,by rw [CNF.eval_append,free,ok];rfl⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (exact_label bs legal)⟩

theorem reading (a w b : Word) (φ : CNF) {j : ℕ} (h : j < w.length) :
    Assignment.get (read (label (a ++ (w ++ b)) φ) a.length) j = Assignment.get w j := by
  let x := label (a ++ (w ++ b)) φ
  have hl : j < x.length := by
    unfold x
    rw [total_len,
      List.length_append,List.length_append]
    omega
  have lookup : Assignment.get (read x a.length) j = Assignment.get x (14*(a.length+j)) := by
    simp [read,Assignment.get,letter,hl]
  refine lookup.trans ?_
  have bound : a.length+j < (a ++ (w ++ b)).length := by
    rw [List.length_append,List.length_append];omega
  have val := read_tag (a ++ (w ++ b)) φ (a.length+j) bound
  refine val.trans ?_
  rw [Assignment.get,List.getElem?_eq_getElem h,Option.getD_some]
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left,List.getElem_append_left h]

theorem available (a w b : Word) {φ : CNF} (legal : φ.Is3CNF)
    (sat : CNF.eval w φ = true) (full : ∀ i ∈ Area.used φ, i < w.length) :
    label (a ++ (w ++ b)) φ ∈ easy := by
  apply success (i:=a.length)
  · rw [total_len,List.length_append,List.length_append]
    omega
  apply (witness_iff legal _ _).mpr
  refine ⟨by simp [read],?_⟩
  exact (Area.agree _ w _ (fun i hi => reading _ _ _ _ (full i hi))).trans sat

def row (L : ℕ) (x : Word) : Table L :=
  fun a => if allow x a.val then 1 else 0
def feed (A : Finset (Index L)) (x : Word) : Sparse.Input A :=
  (fun a => row L x a.val,tape L x)
def Charge (A : Finset (Index L)) (q k : ℕ) :=
  ∃ f : Wire (Sparse.Input A), Parity.Computes k f ∧
    ∀ x : Word, x.length ≤ L → (f (feed A x) ≠ 0 ↔ x ∈ atTop q)

theorem same {x : Word} (h : x ∈ ThreeSAT.language → x ∈ easy) :
    tensor (feasible x) = Source.allSlices x ∧ ∀ L, row L x = tab L x := by
  have e (w : Word) : allow x w ↔ ThreeSAT.Witness x w :=
    ⟨And.right,fun ok => ⟨h ((ThreeSAT.mem_language_iff_witness _).mpr ⟨w,ok⟩),ok⟩⟩
  refine ⟨congrArg tensor (funext fun a => propext (e a.val)),fun L => ?_⟩
  funext w
  simp only [row,tab,e]

theorem shared {A : Finset (Index L)} (cover : Sparse.Covers A)
    (hm : 0 < m) (budget : L ≤ m^4) (hq : 15 ≤ q) :
    ∃ f : Wire (Sparse.Input A), Parity.Computes (8*m^3) f ∧
      ∀ x : Word, x.length ≤ L →
        (f (Sparse.present A x) ≠ 0 ↔ x ∈ Source.expensive q) ∧
        (f (feed A x) ≠ 0 ↔ x ∈ atTop q) := by
  let desc := fun (z : Description L) (i : ↥A) => meaning z i.val
  obtain ⟨f,hf,z,ok⟩ := Parity.short_description desc (description_bound hm budget)
  have proj : Aff (fun x : Sparse.Input A => x.1) := by intro x y; simp
  have works (x : Word) (len : x.length ≤ L) :
      f (Sparse.present A x).1 ≠ 0 ↔ x ∈ Source.expensive q := by
    rw [← Sparse.correct cover len hq]
    by_cases nil : tab L x = 0
    · have eq : (Sparse.present A x).1 = 0 := funext (fun a => congrFun nil a.val)
      simp [eq,z]
    obtain ⟨d,eq⟩ := represents len nil
    exact not_congr (ok _ ⟨d,funext fun a => congrFun eq a.val⟩)
  refine ⟨_,hf.pull proj,fun x len => ⟨works x len,?_⟩⟩
  change f (feed A x).1 ≠ 0 ↔ _
  rw [(solved hq).1]
  by_cases e : x ∈ easy
  · have eq : (feed A x).1 = (Sparse.present A x).1 := by
      funext a
      simp [feed,Sparse.present,row,tab,allow,e]
    rw [eq,works x len,Source.threshold hq]
    exact iff_of_true (sound e) e
  · have eq : (feed A x).1 = 0 := by funext a; simp [feed,row,allow,e]
    simp [eq,z,e]

theorem common_upper (sq : L ≤ s^2) (hm : 0 < m) (budget : L ≤ m^4) (hq : 15 ≤ q) :
    ∃ A : Finset (Index L), A.card ≤ (L+1)^2 * 2^s ∧
      Sparse.Solves A q (8*m^3) ∧ Charge A q (8*m^3) := by
  obtain ⟨A,size,cover⟩ := Sparse.dictionary sq
  obtain ⟨f,hf,both⟩ := shared cover hm budget hq
  exact ⟨A,size,⟨f,hf,fun x l => (both x l).1⟩,⟨f,hf,fun x l => (both x l).2⟩⟩

end
end VerifierLift.Control

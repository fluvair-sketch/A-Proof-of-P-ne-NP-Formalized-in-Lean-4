import CounterNet
import Tableau
import ReaderSearch

/-!
# One original 3SAT reader, queried about any chosen gate

The input witness is real: it satisfies the verifier, whereas the altered
circuit fails on the same input. No counterexample table is supplied to the
query generator. The formalization proves finite semantics, not an end-to-end
machine-time bound for the compiler or for selecting candidate coefficients.
-/
namespace GateSelf.Site
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness)
variable {n o k : ℕ}

private def pin {N} (i j : Fin N) : LocalCNF.Rule N :=
  ⟨i,j,j,fun a b _ => decide (a = 1 ∧ b ≠ 1)⟩

private theorem pinned {N} (cs : List (LocalCNF.Rule N)) (z : Vec N) (i j : Fin N) :
    LocalCNF.All (pin i j :: cs) z ↔ (z i = 1 ∧ z j ≠ 1) ∧ LocalCNF.All cs z := by
  simp only [LocalCNF.All,List.mem_cons,forall_eq_or_imp,LocalCNF.Holds,pin,decide_eq_true_eq]

/-- The very codes on which the fixed reader will be run. -/
theorem make_question (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k) :
    ∃ (z : List Bool) (decode : List Bool → Vec n),
      (∀ w, Witness z w → s.Fails (verified V) a (decode w)) ∧
      (∀ x, s.Fails (verified V) a x → ∃ w, Witness z w) := by
  obtain ⟨N,cs,ix,ox,hs,ht⟩ := Tableau.represents (s.counterNet V a)
  let board := pin (ox 0) (ox 1) :: cs
  let readX := fun z : Vec N => fun i : Fin n => z (ix (Fin.castAdd o i))
  let readW := fun z : Vec N => fun j : Fin o => z (ix (Fin.natAdd n j))
  have join (z : Vec N) : Fin.append (readX z) (readW z) = (fun j => z (ix j)) :=
    Fin.append_castAdd_natAdd (f:=fun j => z (ix j))
  refine ⟨LocalCNF.encode board,fun w => readX (LocalCNF.decode N w),?_,?_⟩
  · intro w hw
    let z := LocalCNF.decode N w
    obtain ⟨out,legal⟩ := (pinned cs z (ox 0) (ox 1)).mp (LocalCNF.sound board w hw)
    apply (s.counter_iff V a (readX z)).mpr
    refine ⟨readW z,?_⟩
    dsimp only
    rw [join z,← hs z legal]
    exact out
  · intro x fail
    obtain ⟨w,hw⟩ := (s.counter_iff V a x).mp fail
    obtain ⟨z,legal,inputs⟩ := ht (Fin.append x w)
    apply LocalCNF.complete board z
    apply (pinned cs z (ox 0) (ox 1)).mpr
    refine ⟨?_,legal⟩
    dsimp only at hw
    rw [← inputs,← hs z legal] at hw
    exact hw

/-- Classical choice packages the finite constructions above; no call to a
SAT solver is used to pick a true input or answer during this step. -/
noncomputable def challenge (s : Site n o k) (V : Net 1 (n+o)) : s.EncodedQuery (verified V) := by
  choose enc dec good full using fun a => s.make_question V a
  exact ⟨enc,dec,good,full⟩

theorem question_iff (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k)
    {r : Reader} (hr : Correct r) :
    r.answers ((s.challenge V).encode a) [] = true ↔ ∃ x, s.Fails (verified V) a x := by
  rw [hr]
  constructor
  · rintro ⟨w,hw,_⟩
    exact ⟨_,(s.challenge V).sound a w hw⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,hw⟩ := (s.challenge V).complete a x hx
    exact ⟨w,hw,w,rfl⟩

/-- Full necessity test. A different failing input may refute each mask.
The right side consists exclusively of the same reader on exact 3SAT words. -/
theorem asks_itself (s : Site n o k) (V : Net 1 (n+o)) {r : Reader} (hr : Correct r) :
    ¬ s.Replaceable (verified V) ↔
      ∀ a : Wire k, r.answers ((s.challenge V).encode a) [] = true := by
  classical
  constructor
  · intro forbid a
    apply (s.question_iff V a hr).mpr
    by_contra none
    apply forbid
    exact ⟨a,fun x w hw => Classical.byContradiction (fun bad => none ⟨x,w,hw,bad⟩)⟩
  · rintro all ⟨a,fit⟩
    obtain ⟨x,w,hw,bad⟩ := (s.question_iff V a hr).mp (all a)
    exact bad (fit x w hw)

/-- This is the precise conditional export: the fixed reader is chosen
BEFORE lengths, verification circuits, solver graphs, sites and bypass masks.
`SearchResult` counts full counterexample calls, not individual answer bits. -/
theorem all_questions (he : Complexity.P = Complexity.NP) :
    ∃ r : Reader, ∃ hr : Correct r, ∀ {n o k : ℕ} (s : Site n o k) (V : Net 1 (n+o)),
      Net.Solves (verified V) s.original →
      Nonempty (s.SearchResult (verified V) ((s.challenge V).toFailureQuery hr)) ∧
      ((∀ a : Wire k, r.answers ((s.challenge V).encode a) [] = true) ↔
       ∃ S : Finset (Vec n), S.card ≤ k+2 ∧ s.Cert (verified V) S) := by
  obtain ⟨r,hr⟩ := reader_of_collapse he
  refine ⟨r,hr,?_⟩
  intro n o k s V ok
  exact ⟨⟨s.selfSearch _ ok _⟩,(s.asks_itself V hr).symm.trans (s.certificate_iff _ ok)⟩
end GateSelf.Site

import OwnCubePressMarkers
import OwnPortFillFP

/-! The maximum witness of a requested feasible length on two lists of
repeated unit clauses. This scanner is a total FP function on arbitrary
strings. Its correctness claim below is restricted to the pinned family.
No solver, advice or original strings are passed to the scanner. -/
namespace FinalWeave.PinMax
open Complexity Complexity.SAT
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.OriginCut.Press.Shared
open scoped Classical
noncomputable section

abbrev W := List Bool
variable {E : ℕ} {X : W → W} {l : W → ℕ}

def seen (b : Bool) (x : W) (i : ℕ) :=
  ∃ k < x.length, (Scan.cell x k).var = i ∧ (Scan.cell x k).sign = b

/- A scan beyond the last clause sees (false,0). The real positive
   unit takes precedence over this padding. On an empty board no
   position is read. -/
def bit (x : W) (i : ℕ) := decide (seen true x i ∨ ¬seen false x i)
def choose (x : W) (l : ℕ) := Assignment.ofFn l (bit x)

theorem seen_fp (b : Bool) (fast : X ∈ FP) (n : UnaryFn l) :
    FPPred (fun t => seen b (X t) (l t)) := by
  have x := mem_FP_comp pairFst_mem_FP fast
  obtain ⟨addr,val⟩ := Scan.read_cell x UnaryFn.index
  have flag : FPPred (fun t =>
      (Scan.cell (X (pairFst t)) (pairSnd t).length).sign=b) := by
    cases b
    · exact val.not.of_iff (fun _ => by simp)
    · exact val
  have found := FPPred.exists_lt (UnaryFn.length fast) ((FPPred.eq addr n.lift).and flag)
  simpa only [seen,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate] using found

theorem choose_fp (a : X∈FP) (b : UnaryFn l) :
    (fun t => choose (X t) (l t))∈FP := by
  have raw := mem_FP_comp pairFst_mem_FP a
  have flag := ((seen_fp true raw UnaryFn.index).or (seen_fp false raw UnaryFn.index).not).flag_mem_FP
  have out := flatMap_range_mem_FP flag b.mem_FP
  simpa only [choose,Assignment.ofFn,bit,List.map_eq_flatMap,Function.comp_apply,
    pairFst_pair,pairSnd_pair,List.length_replicate] using out

private theorem labels_iff (x : Pairs.Input E) (m : Lit) :
    Scan.mark (Binary.puzzle x x) m ↔ ∃ i : Fin E, m=⟨x i,i.val⟩ := by
  have get (i : Fin E) : Assignment.get (List.ofFn x) i.val = x i := by
    have sm : i.val < (List.ofFn x).length := by simp
    simp only [Assignment.get,List.getElem?_eq_getElem sm,List.getElem_ofFn,Option.getD_some]
  rw [Binary.puzzle,Scan.as_units]
  constructor
  · rintro ⟨a,c,h⟩
    obtain ⟨v,mem,e⟩ := List.mem_map.mp ((List.mem_append.mp h).elim id id)
    obtain ⟨k,range,rfl⟩ := List.mem_map.mp mem
    let i : Fin E := ⟨k,List.mem_range.mp range⟩
    refine ⟨i,?_⟩
    rw [←get]
    simp only [Scan.triple,List.cons.injEq] at e
    exact e.2.1.symm
  rintro ⟨i,rfl⟩
  refine ⟨⟨x i,i.val⟩,⟨x i,i.val⟩,List.mem_append.mpr (.inl ?_)⟩
  refine List.mem_map.mpr ⟨⟨x i,i.val⟩,?_,rfl⟩
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,by simp only [get]⟩

private theorem real_cell (x : Pairs.Input E) (k : ℕ) :
    (∃ i : Fin E, Scan.cell (Binary.code x x) k=⟨x i,i.val⟩) ∨
      Scan.cell (Binary.code x x) k=Scan.blank :=
  ((Scan.read_all (Binary.legal x x)).1 k).imp_left (labels_iff x _).mp

theorem locked (x : Pairs.Input E) (i : Fin E) : bit (Binary.code x x) i.val = x i := by
  have exists_at : seen (x i) (Binary.code x x) i.val := by
    obtain ⟨k,small,h⟩ := (Scan.read_all (Binary.legal x x)).2 _
      ((labels_iff x _).mpr ⟨i,rfl⟩)
    refine ⟨k,small,?_,?_⟩ <;> rw [Binary.code,h]
  have pos : seen true (Binary.code x x) i.val → x i=true := by
    rintro ⟨k,_,v,s⟩
    rcases real_cell x k with ⟨j,e⟩ | e
    · rw [e] at v s
      exact (congrArg x (Fin.ext v)).symm.trans s
    rw [e] at s
    exact (Bool.false_ne_true s).elim
  apply Bool.eq_iff_iff.mpr
  rw [bit,decide_eq_true_iff]
  constructor
  · rintro (p|n)
    · exact pos p
    exact Bool.eq_true_of_not_eq_false (fun no => n (no ▸ exists_at))
  exact fun yes => .inl (yes ▸ exists_at)

theorem free (x : Pairs.Input E) (k : ℕ) (out : E≤k) :
    bit (Binary.code x x) k=true := by
  rw [bit,decide_eq_true_iff]
  right
  rintro ⟨j,lt,v,_⟩
  rcases real_cell x j with ⟨i,e⟩|e
  · rw [e] at v
    exact (Nat.not_lt_of_ge out) ((show i.val=k from v) ▸ i.isLt)
  rw [e] at v
  have zero : 0=k := v
  have e0 : E=0 := by omega
  subst E
  simp [Binary.code,Binary.puzzle,Binary.units,KnotRoundTrip.Next.Feasible.Pins.extra] at lt

private theorem monotone {u v : W} (same : u.length=v.length)
    (h : ∀ k < u.length, Assignment.get u k=true → Assignment.get v k=true) : u≤v := by
  induction u generalizing v with
  | nil =>
    have e : v=[] := List.length_eq_zero_iff.mp same.symm
    rw [e]
  | cons a t ih =>
    cases v with
    | nil => simp at same
    | cons b s =>
      have first : a=true → b=true := h 0 (by simp)
      have rest : t≤s := ih (Nat.succ.inj same) (fun i l => h (i+1) (Nat.succ_lt_succ l))
      cases a with
      | false =>
        cases b
        · exact List.cons_le_cons false rest
        exact (show false::t < true::s from List.Lex.rel (by decide)).le
      | true =>
        rw [first rfl]
        exact List.cons_le_cons true rest

theorem maximum {i j : Pairs.Input E} {w : W}
    (hit : SAT.ThreeSAT.Witness (Binary.code i j) w) :
    let v := choose (Binary.code i j) w.length
    SAT.ThreeSAT.Witness (Binary.code i j) v ∧ v.length=w.length ∧ w≤v := by
  obtain ⟨⟨φ,printed,bound,ok⟩,syntaxOK⟩ := hit
  have p : Binary.puzzle i j=φ := CNF.encode_injective printed
  subst φ
  rw [Binary.puzzle,CNF.eval_append,Bool.and_eq_true,Binary.reads,Binary.reads] at ok
  have eq : i=j := funext fun k => (ok.1 k).symm.trans (ok.2 k)
  subst j
  let v := choose (Binary.code i i) w.length
  have same : v.length=w.length := Assignment.ofFn_length ..
  have agrees (k : Fin E) : Assignment.get v k.val=i k := by
    by_cases l : k.val<w.length
    · exact (Assignment.ofFn_get _ l).trans (locked i k)
    have vout : v.length≤k.val := same.trans_le (le_of_not_gt l)
    rw [←ok.1 k]
    simp only [Assignment.get,List.getElem?_eq_none vout,List.getElem?_eq_none (le_of_not_gt l)]
  refine ⟨⟨⟨Binary.puzzle i i,rfl,same.trans_le bound,?_⟩,syntaxOK⟩,same,
    monotone same.symm ?_⟩
  · rw [Binary.puzzle,CNF.eval_append,Bool.and_eq_true,Binary.reads]
    exact ⟨agrees,agrees⟩
  intro k inside yes
  by_cases inE : k < E
  · exact (agrees ⟨k,inE⟩).trans ((ok.1 ⟨k,inE⟩).symm.trans yes)
  exact (Assignment.ofFn_get _ inside).trans (free i k (le_of_not_gt inE))

end
end FinalWeave.PinMax
#print axioms FinalWeave.PinMax.maximum
#print axioms FinalWeave.PinMax.choose_fp

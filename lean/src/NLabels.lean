import NGrowth
import NAddress
import WMixed
import GMax

/-! The very same address across different rows. A YES input in this
experiment comes with a full suffix of ones. Every Tseitin variable is
set to true, which is valid because each old last pair already passes. -/
namespace KnotRoundTrip.Next.Fan
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best)
open Shores (span payload)
open scoped Classical
noncomputable section
variable {n : ℕ} {φ : CNF}

theorem extension (h : φ.Is3CNF) (a : TotalAssignment) (k : ℕ)
    (r : Right (Guard.rest a) φ) (f : ∀ i, k ≤ i → i < k+φ.length → a i=true) :
    CNF.evalTotal a (part k φ)=true := by
  induction φ generalizing k with
  | nil =>
    rw [part_nil]
    simp [CNF.evalTotal,Clause.evalTotal,Guard.pin]
  | cons c t ih =>
    obtain ⟨l,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨x,y,z,rfl⟩ := triple l
    have u := r x y z List.mem_cons_self
    have live : a k=true := f _ le_rfl (by simp)
    have rest := ih v (k+1) (fun i j l m => r _ _ _ (List.mem_cons_of_mem _ m))
      (fun i lo hi => f i (by omega) (by rw [List.length_cons];omega))
    have e : Clause.evalTotal a [rise y,rise z]=true := u
    rw [part_cons]
    change (_ && (_ && CNF.evalTotal a (part (k+1) t)))=true
    rw [rest,Bool.and_true,Bool.and_eq_true]
    constructor
    · simp [Clause.evalTotal,live]
    · exact Bool.or_eq_true_iff.mpr (.inr e)

def aug (u : Block n) : Block (n+1) := Fin.cons true u
def rest (n : ℕ) := longSize n - n
def code (u : Block n) := column (aug u) (rest n)
def assignment (u : Block n) := fill (aug u) (rest n)

theorem reads (u : Block n) :
    read n (Guard.rest (Assignment.get (assignment u)))=u := by
  funext i
  have h := read_fill (aug u) (rest n) i.succ
  simpa only [read,Guard.rest,assignment,Fin.val_succ,aug,Fin.cons_succ] using h

theorem room (n : ℕ) : n+1+rest n=longSize n+1 ∧ 0<rest n := by
  have e := too_large n
  unfold rest;omega

theorem all_bits (r : Rule n) (u : Block n) (a : r.fits u) :
    ThreeSAT.Witness (panel r) (assignment u) := by
  have l := room n
  have high : ∀ i, n+1 ≤ i → i ≤ longSize n → Assignment.get (assignment u) i=true :=
    fun i lo hi => tail_fill _ _ _ lo (by omega)
  have ok : CNF.evalTotal (Guard.rest (Assignment.get (assignment u))) (formula r)=true := by
    rw [truth,reads]
    exact ⟨high (n+1) le_rfl (by omega),a⟩
  refine ⟨⟨_,fixed r,?_,?_⟩,(Guard.empty (source r)).2⟩
  · rw [assignment,len_fill,long];omega
  rw [← CNF.evalTotal_get_internal]
  have b := too_large n
  exact extension (syntax_ok _) _ _ (good_tail _ _ ok)
    (fun i lo hi => high i (by omega) (by rw [number] at hi;omega))

theorem syntax_col (r : Rule n) (u : Block n) (a : r.fits u) :
    candidate (panel r) (code u) ∧ Sign.normal (panel r) (code u) ∧
      code u≠Register.origin (panel r) ∧ Guard.start (panel r)<code u := by
  have l := long r
  have s := (room n).1
  have dim : span (panel r)=2*(n+1+rest n)+4 := by unfold span;omega
  have w := all_bits r u a
  have eq : code u=Shape.encode (span (panel r)) (assignment u) := by
    rw [dim];rfl
  have j : candidate (panel r) (code u) := eq.symm ▸ Shape.accepted w
  refine ⟨j,⟨j,.inr ?_⟩,?_,?_⟩
  · rw [j.1,eq,Shape.decoded]
  · intro e
    have t : Shores.side (code u)=true := rfl
    rw [e,Register.origin,Shores.repeated_side] at t;contradiction
  rw [eq]
  apply Guard.higher w
  exact (read_fill (aug u) (rest n) 0).trans (by simp [aug])

theorem top_data (r : Rule n) {w : W} (h : ThreeSAT.Witness (panel r) w)
    (yes : Assignment.get w 0=true) : n+1≤w.length ∧ dominates (aug r.value) w := by
  obtain ⟨⟨ψ,e,_,t⟩,_⟩ := h
  have eq := CNF.encode_injective ((fixed r).symm.trans e)
  subst ψ
  have raw := CNF.evalTotal_to3Aux_sound_internal (Assignment.get w) (beginAt n)
    (Guard.guarded (formula r)) t
  rw [Guard.semantics,yes] at raw
  obtain ⟨mark,m⟩ := (truth r _).mp raw
  have l : n+1<w.length := by
    by_contra! no
    change Assignment.get w (n+1)=true at mark
    rw [Assignment.get,List.getElem?_eq_none no] at mark;contradiction
  refine ⟨l.le,?_⟩
  intro i old q
  cases i using Fin.cases with
  | zero => simp [aug]
  | succ i =>
    simp only [aug,Fin.cons_succ]
    refine Rule.high m i (fun j u => ?_) q
    have e := old j.succ (Fin.succ_lt_succ_iff.mpr u)
    simpa only [read,Guard.rest,Fin.val_succ,aug,Fin.cons_succ] using e

theorem highest (r : Rule n) : best (panel r) (code r.value) := by
  apply largest (x:=panel r) (a:=aug r.value) (s:=rest n)
    (by rw [long];exact (room n).1.symm) (all_bits r _ r.self)
  intro w h
  by_cases b : Assignment.get w 0=true
  · exact Or.inl (top_data r h b)
  right
  refine ⟨Bool.eq_false_iff.mpr b,?_⟩
  rw [List.ofFn_succ,SAT.doubleBits_cons,List.cons_append,List.cons_append]
  simp only [aug,Fin.cons_zero]
  exact ⟨_,rfl⟩

theorem code_inj : Function.Injective (@code n) := by
  intro u v e
  have eq : assignment u=assignment v := by
    have m := congrArg payload e
    simp only [code,column,Shape.decoded] at m
    exact m
  exact (reads u).symm.trans ((congrArg (fun w => read n (Guard.rest (Assignment.get w))) eq).trans
    (reads v))

end
end KnotRoundTrip.Next.Fan

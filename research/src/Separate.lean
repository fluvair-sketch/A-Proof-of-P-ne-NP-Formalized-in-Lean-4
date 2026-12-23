import Dictionary
import ForcedWord
import ColorThread

/-! # An unconditional common point for separate finite messages

Each test is permitted an arbitrary finite range summary of p and an
arbitrary function of the ENTIRE formula and that summary. No effectiveness
is required. Joint random access to formula bits indexed by p is not a
separate finite-message operation. All observations below are parent tests;
any fixed append or finite list of prefix edits can be built into a summary.
-/
namespace Separate
open Filter Track LivePairs LiveFork OnePoint
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

structure Question where
  size : ℕ
  key : Word → Fin size
  reply : Word → Fin size → Bool

def ask (q : Question) (x : Query) := q.reply x.1 (q.key x.2)

def query (p : Query) (q : Question) := ask q p

/-- The coordinate values themselves are preserved, not merely the chosen
partition. One formula and one witness support a whole finite transcript. -/
theorem one_thread (s : Finset Question) (m : ℕ) :
    ∃ (a : Word) (t : Thread m), t.x = ForcedWord.board a ∧ t.w = a ++ [true] ∧
      ∀ i j, ∀ q ∈ s, ask q (t.parent i) = ask q (t.parent j) := by
  let I := (t : ↥s) → Fin t.val.size
  let g : Word → I := fun p t => t.val.key p
  obtain ⟨a,f,b,inc,lo,step,agree,flip⟩ := ColorThread.alternate g m
  have sub (i : Fin (m+1)) : (a ++ [true]).take (f i) = a.take (f i) :=
    List.take_append_of_le_length (lo i).le
  let t : Thread m := ⟨ForcedWord.board a,a ++ [true],f,b,ForcedWord.truth a,inc,
    fun i => by simp only [List.length_append,List.length_cons,List.length_nil]; exact (lo i).trans_le (Nat.le_succ _),
    fun i => by rw [sub]; exact ForcedWord.force _ _ _ (step i),flip⟩
  refine ⟨a,t,rfl,rfl,?_⟩
  intro i j q hq
  change q.reply _ (q.key ((a ++ [true]).take (f i))) = q.reply _ (q.key ((a ++ [true]).take (f j)))
  rw [sub,sub]
  exact congrArg (q.reply _) (congrFun (agree i j) ⟨q,hq⟩)

def Persistent (z : Question → Bool) : Prop := ∀ (s : Finset Question) (m : ℕ),
  ∃ (a : Word) (t : Thread m), t.x = ForcedWord.board a ∧ t.w = a ++ [true] ∧
    ∀ i, ∀ q ∈ s, ask q (t.parent i) = z q

/-- There may be uncountably many tests. Use a common ultrafilter on
finite challenges, not a sequential compactness assumption for this product. -/
theorem persistent : ∃ z, Persistent z := by
  let A := Finset Question × ℕ
  choose a t board witness same using fun h : A => one_thread h.1 h.2
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter A)
  have stable (q : Question) : ∃ b : Bool, ∀ᶠ i in U, ask q ((t i).parent 0) = b := by
    apply (Ultrafilter.eventually_exists_iff (f:=U)
      (P:=fun b i => ask q ((t i).parent 0) = b)).mp
    exact Eventually.of_forall fun i => ⟨_,rfl⟩
  choose z hz using stable
  refine ⟨z,fun s m => ?_⟩
  have all : ∀ᶠ i in U, ∀ q ∈ s, ask q ((t i).parent 0) = z q :=
    (eventually_all_finset s).mpr fun q _ => hz q
  obtain ⟨i,ge,ok⟩ := (((eventually_ge_atTop ((s,m) : A)).filter_mono hU).and all).exists
  have mn : m ≤ i.2 := ge.2
  let e : Fin (m+1) → Fin (i.2+1) := Fin.castLE (Nat.succ_le_succ mn)
  let u : Thread m := ⟨(t i).x,(t i).w,(t i).time ∘ e,(t i).bit ∘ e,(t i).accepted,
    fun _ _ h => (t i).increasing (show e _ < e _ from h),fun j => (t i).inside (e j),
    fun j => (t i).forced (e j),fun j => (t i).changes (Fin.castLE mn j)⟩
  refine ⟨a i,u,board i,witness i,?_⟩
  intro j q hq
  exact (same i (e j) 0 q (ge.1 hq)).trans (ok q hq)

/-- One point in the common closure of the two arms in the separate-report
product. The representatives come from one actual verifying path. -/
theorem realizes {z} (h : Persistent z) (b : Bool) (s : Finset Question) :
    ∃ p, Forced p b ∧ (∃ a, p.1 = ForcedWord.board a) ∧ ∀ q ∈ s, ask q p = z q := by
  obtain ⟨a,t,board,_,all⟩ := h s 1
  obtain ⟨i,ib⟩ := Orbit.both_bits t le_rfl b
  have hf : Forced (t.parent i) (t.bit i) := t.forced i
  exact ⟨t.parent i,ib ▸ hf,⟨a,board⟩,all i⟩

def side (b : Bool) := {p : Query | Forced p b ∧ ∃ a, p.1 = ForcedWord.board a}

theorem contact : ∃ z : Question → Bool, Persistent z ∧
    z ∈ closure (query '' side false) ∧ z ∈ closure (query '' side true) := by
  obtain ⟨z,h⟩ := persistent
  have both (b : Bool) : z ∈ closure (query '' side b) := by
    choose p hp hb all using (fun s => realizes h b s)
    have lim : Tendsto (fun s => query (p s)) atTop (nhds z) := by
      apply tendsto_pi_nhds.mpr
      intro q
      exact tendsto_nhds_of_eventually_eq ((eventually_finset_mem_atTop q).mono fun s hs => all s q hs)
    exact mem_closure_of_tendsto lim (Eventually.of_forall fun i => ⟨p i,⟨hp i,hb i⟩,rfl⟩)
  exact ⟨z,h,both false,both true⟩
end
end Separate

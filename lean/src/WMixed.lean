import JLocalGate
import CCanonical

/-! A canonical highest address has odd zero-count unless it is
the all-zero fallback. That word has even length. The sign is a
character of the ADDRESS cube, not a crossing convention. -/
namespace KnotRoundTrip.Next.Sign
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built candidate best marks allowed)
open Plain (sound price)
open Stars (W)
open Shores (span payload SAT3)
open Register (origin)
open scoped Classical
noncomputable section
variable {x y a : W} {d : W → Bool}

def phase (w : W) : ℤ := (-1:ℤ)^(w.count false)
def normal (x a : W) := candidate x a ∧
  (a = origin x ∨ a=Shape.encode a.length (payload a))
def cut (x : W) (d : W → Bool) (a : W) := d a && decide (normal x a)
def lift (d : Register.Gate) : Register.Gate := fun x => cut x (d x)
def total (x : W) (d : W → Bool) : ℤ := ∑ a∈marks x (cut x d), phase a

theorem public_cut {e : Register.Gate} (p : Public e) : Public (lift e) := by
  have r := mem_FP_comp pairSnd_mem_FP Shape.rebuild
  have t := (Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (Shores.repeated_fp false))).or
    (Board.eq_fp pairSnd_mem_FP r)
  exact (p.and ((Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).and t)).of_iff
    (fun _ => by rw [lift,cut,Bool.and_eq_true_iff,decide_eq_true_iff];rfl)

theorem normalized {h : W} (e : best x h) : normal x h := by
  refine ⟨e.1,or_iff_not_imp_left.mpr fun n => ?_⟩
  rw [e.1.1]
  exact (Shape.canonical e n).2

theorem safe (b : Built x y) (s : sound x y d) : sound x y (cut x d) := by
  intro a m no
  by_contra miss
  have h : Shores.hole y a := ⟨(b.2.1 _).mpr (allowed.mp m),miss⟩
  rw [cut,Plain.says_no b h _ s,decide_eq_true (normalized ((Thread.missing b _).mp h))] at no
  contradiction

theorem double (w : W) : (SAT.doubleBits w).count false=2*w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [SAT.doubleBits_cons,ih];omega

theorem positive (x : W) : phase (origin x)=1 := by
  simp only [phase,origin,Shores.repeated,List.count_replicate,span]
  change (-1:ℤ)^(2*x.length+6)=1
  rw [show 2*x.length+6=2*(x.length+3) by omega,pow_mul];simp
theorem negative (L : ℕ) (w : W) : phase (Shape.encode L w)= -1 := by
  simp [phase,Shape.encode,List.count_append,List.count_replicate,double,pow_add,pow_mul]

theorem chi (v : normal x a) : phase a=if a = origin x then 1 else -1 := by
  by_cases e : a = origin x
  · rw [ite_eq_left e,e,positive]
  rw [ite_eq_right e]
  exact (congrArg phase (v.2.resolve_left e)).trans (negative _ _)

theorem balance (x : W) (d : W → Bool) :
    total x d + ((marks x (cut x d)).card:ℤ) =
      if origin x ∈ marks x (cut x d) then 2 else 0 := by
  let T := marks x (cut x d)
  have val {a : W} (m : a∈T) : normal x a :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp m).2).2
  calc
    _ = ∑ a∈T, (phase a+1) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one];rfl
    _ = ∑ a∈T, if a = origin x then (2:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro a h;rw [chi (val h)];split <;> decide
    _ = _ := by simp [T]

theorem peak {h : W} (b : Built x y) (s : sound x y d) (m : best x h) :
    h∈marks x (cut x d) := Finset.mem_filter.mpr
  ⟨allowed.mpr m.1.1,Plain.says_no b ((Thread.missing b _).mpr m) _ (safe b s)⟩

theorem vs (b : Built x y) (s : sound x y d) (sat : x∈SAT3) :
    total x d≤0 ∧ (total x d=0 → ∀ a∈marks x (cut x d), a≠origin x → best x a) := by
  obtain ⟨h,m,_⟩ := Thread.max_unique x
  let T := marks x (cut x d)
  have main : h∈T := peak b s m
  have diff : origin x≠h := by
    intro z
    have p := (Thread.answer m).1.mpr sat
    rw [←z,origin,Shores.repeated_side] at p;contradiction
  have eq := balance x d
  by_cases o : origin x∈T
  · rw [ite_eq_left o] at eq
    have sub : ({origin x,h}:Finset W)⊆T := by
      intro a u
      rw [Finset.mem_insert,Finset.mem_singleton] at u
      rcases u with rfl|rfl
      · exact o
      exact main
    have size : ({origin x,h}:Finset W).card=2 := by simp [diff]
    have ge := size.symm.trans_le (Finset.card_le_card sub)
    change total x d+(T.card:ℤ)=2 at eq
    refine ⟨by omega,fun zero a mem n => ?_⟩
    have e := Finset.eq_of_subset_of_card_le sub (by omega)
    change a∈T at mem
    rw [←e,Finset.mem_insert,Finset.mem_singleton] at mem
    rwa [mem.resolve_left n]
  rw [ite_eq_right o] at eq
  have t : 0<T.card := Finset.card_pos.mpr ⟨_,main⟩
  change total x d+(T.card:ℤ)=0 at eq
  exact ⟨by omega,fun h => by omega⟩

theorem encoded (b : Built x y) (s : sound x y d) : total x d≤0 ↔ x∈SAT3 := by
  refine ⟨?_,fun t => (vs b s t).1⟩
  intro e
  by_contra no
  have only : marks x (cut x d)={origin x} := by
    ext a
    rw [Finset.mem_singleton]
    constructor
    · intro z
      have h : normal x a := of_decide_eq_true
        (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp z).2).2
      rcases h.1.2 with r|⟨_,t⟩
      · exact r
      exact (no ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,t⟩)).elim
    rintro rfl
    exact peak b s (Thread.zero_case no)
  rw [total,only,Finset.sum_singleton,positive] at e
  omega

end
end KnotRoundTrip.Next.Sign

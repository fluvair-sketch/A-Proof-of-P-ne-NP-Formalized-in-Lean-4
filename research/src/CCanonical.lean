import CExpo
import VarArea

/-! For a positive terminal the unused variables in its decoded payload
must be true. The remaining bits are determined by the maximal completion
of a (possibly noncanonical) pairFst. The all-zero fallback is separate. -/
namespace KnotRoundTrip.Next.Shape
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best)
open Stars (W)
open Shores (payload span)
open scoped Classical
noncomputable section

def encode (L : ℕ) (w : W) : W :=
  true::(SAT.doubleBits w ++ true::false::List.replicate (L-(2*w.length+3)) true)

theorem read (w z : W) : pairFst (SAT.doubleBits w ++ true::false::z)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> rw [SAT.doubleBits_cons,List.cons_append,List.cons_append,pairFst,ih]

theorem decoded (L : ℕ) (w : W) : payload (encode L w)=w := read _ _

theorem length {L : ℕ} {w : W} (ok : 2*w.length+3≤L) :
    (encode L w).length=L := by
  simp [encode];omega

theorem accepted {x w : W} (yes : ThreeSAT.Witness x w) :
    candidate x (encode (span x) w) := by
  have le := ThreeSAT.witness_length_le _ _ yes
  exact ⟨length (by unfold span;omega),Or.inr ⟨rfl,by rw [Thread.verifies,decoded];exact yes⟩⟩

theorem prepend_le {a b : W} {c : Bool} (h : a≤b) : c::a≤c::b := by
  rcases h.eq_or_lt with e|l
  · rw [e]
  · exact le_of_lt (List.Lex.cons l)

theorem cap (v : W) (k : ℕ) (len : v.length=2*(pairFst v).length+2+k) :
    v ≤ SAT.doubleBits (pairFst v) ++ true::false::List.replicate k true := by
  induction v using pairFst.induct with
  | case1 z ih =>
    rw [pairFst,SAT.doubleBits_cons,List.cons_append,List.cons_append]
    rw [pairFst,List.length_cons,List.length_cons,List.length_cons] at len
    exact prepend_le (prepend_le (ih (by omega)))
  | case2 z ih =>
    rw [pairFst,SAT.doubleBits_cons,List.cons_append,List.cons_append]
    rw [pairFst,List.length_cons,List.length_cons,List.length_cons] at len
    exact prepend_le (prepend_le (ih (by omega)))
  | case3 v no0 no1 =>
    rcases v with _|⟨a,_|⟨b,z⟩⟩
    · simp [pairFst] at len;omega
    · cases a <;> simp [pairFst] at len <;> omega
    cases a <;> cases b
    · exact (no0 z rfl).elim
    · exact le_of_lt (List.Lex.rel (by decide : false<true))
    · change true::false::z≤true::false::List.replicate k true
      change z.length+1+1=2*0+2+k at len
      exact prepend_le
        (prepend_le (Peak.ceiling z k (by omega)))
    · exact (no1 z rfl).elim

theorem canonical {x h : W} (win : best x h) (hi : h≠Shores.repeated x false) :
    ThreeSAT.Witness x (payload h) ∧ h=encode (span x) (payload h) := by
  obtain ⟨on',ok⟩ := win.1.2.resolve_left hi
  refine ⟨ok,le_antisymm ?_ (win.2 _ (accepted ok))⟩
  have size := win.1.1
  have width := ThreeSAT.witness_length_le _ _ ok
  cases h with
  | nil => simp [span] at size
  | cons b v =>
    change b=true at on';subst b
    change (pairFst v).length≤x.length+1 at width
    rw [List.length_cons] at size
    apply prepend_le
    apply cap
    unfold span at *
    change v.length=2*(pairFst v).length+2+(2*x.length+6-(2*(pairFst v).length+3))
    omega

theorem bit_swap (l s : W) (j : ℕ) (ne : j≠l.length) :
    Assignment.get (l++true::s) j=Assignment.get (l++false::s) j := by
  by_cases h : j<l.length
  · simp only [Assignment.get,List.getElem?_append_left h]
  obtain ⟨u,e⟩ : ∃ u, j-l.length=u+1 := ⟨j-l.length-1,by omega⟩
  simp only [Assignment.get,List.getElem?_append_right (le_of_not_gt h),e,List.getElem?_cons_succ]

theorem larger (L : ℕ) (l s : W) :
    encode L (l++false::s)<encode L (l++true::s) := by
  simp only [encode,SAT.doubleBits,List.flatMap_append,List.flatMap_cons,List.append_assoc,
    List.cons_append,List.nil_append]
  exact List.Lex.cons (List.append_left_lt (List.Lex.rel (by decide : false<true)))

def zeros (w : W) := (Finset.range w.length).filter fun i => Assignment.get w i=false
def charge (w : W) := ∑ i ∈ zeros w, (2*i+1)

theorem used {x h : W} (win : best x h) {φ : CNF} (eq : x=φ.encode)
    {w : W} (yes : ThreeSAT.Witness x w) (sat : CNF.eval w φ=true)
    (top : h=encode (span x) w) : zeros w ⊆ VerifierLift.Area.used φ := by
  intro i m
  obtain ⟨mem,no⟩ := Finset.mem_filter.mp m
  have l := Finset.mem_range.mp mem
  have e : w=w.take i++false::w.drop (i+1) := by
    have atI : w[i]=false := by simpa [Assignment.get,l] using no
    calc
      w = w.take (i+1) ++ w.drop (i+1) := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_succ_eq_append_getElem l,atI,List.append_assoc];rfl
  by_contra miss
  let z := w.take i++true::w.drop (i+1)
  have same : CNF.eval z φ=true := by
    have a := VerifierLift.Area.agree φ (w.take i++false::w.drop (i+1)) z
      (fun j hj => bit_swap _ _ _ (by
        rw [List.length_take, min_eq_left l.le]
        exact fun g => miss (g ▸ hj)))
    rw [← e] at a
    exact a.trans sat
  have len : z.length=w.length := by
    simp only [z,List.length_append,List.length_take,List.length_cons,List.length_drop];omega
  have good : ThreeSAT.Witness x z := ⟨⟨φ,eq,len.trans_le (ThreeSAT.witness_length_le _ _ yes),same⟩,yes.2⟩
  have small := win.2 _ (accepted good)
  rw [top] at small
  have high := larger (span x) (w.take i) (w.drop (i+1))
  rw [← e] at high
  exact (not_lt_of_ge small) high

theorem bound {x h : W} (win : best x h) (hi : h≠Shores.repeated x false) :
    charge (payload h)≤x.length := by
  obtain ⟨ok,eq⟩ := canonical win hi
  obtain ⟨φ,e,_,hit⟩ := ok.1
  have sub := used win e ok hit eq
  have l := (VerifierLift.Area.lit_mass φ.flatten).trans (VerifierLift.Area.flat_len φ)
  rw [e]
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Nat.zero_le _)).trans l

end
end KnotRoundTrip.Next.Shape

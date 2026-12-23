import PositiveClock

/-! Strengthen the requested witness: return a candidate and ALL the
positive two-bit tags supported by this candidate. There is no negative
answer field. Labels 00, 01, 10 are mandatory, and 11 is mandatory
when this candidate is strictly larger. Verification is in P. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Thread (best candidate leading)
open Stars (W)
open scoped Classical
noncomputable section

abbrev Tag := Bool × Bool
def three : List Tag := [(false,false),(false,true),(true,false)]
def four : List Tag := three ++ [(true,true)]
def bits (l : List Tag) := l.flatMap fun p => [p.1,p.2]
def tags (a b : W) := if leading a b then four else three
def pack (a b : W) := pair b (bits (tags a b))
def validPacket (x a w : W) := witness x a (pairFst w) ∧ w=pack a (pairFst w)
def listed (a w : W) (s t : Bool) := (s,t) ∈ tags a (pairFst w)

theorem code (a b : W) : pairFst (pack a b)=b ∧ pairSnd (pack a b)=bits (tags a b) :=
  ⟨pairFst_pair _ _,pairSnd_pair _ _⟩
theorem packed (x a b : W) : validPacket x a (pack a b) ↔ witness x a b := by
  rw [validPacket,(code a b).1,and_iff_left rfl]

theorem tags_fp {a b : W → W} (fa : a ∈ FP) (fb : b ∈ FP) :
    (fun z => bits (tags (a z) (b z))) ∈ FP := by
  apply mem_FP_of_eq ((Thread.leading_fp fa fb).ite_mem_FP
    (constFn_mem_FP (bits four)) (constFn_mem_FP (bits three)))
  intro z
  by_cases h : leading (a z) (b z) <;> simp [h,tags]

theorem pack_fp {a b : W → W} (fa : a ∈ FP) (fb : b ∈ FP) :
    (fun z => pack (a z) (b z)) ∈ FP := mem_FP_pair fb (tags_fp fa fb)

theorem valid_fp {x a w : W → W} (fx : x ∈ FP) (fa : a ∈ FP) (fw : w ∈ FP) :
    FPPred (fun z => validPacket (x z) (a z) (w z)) := by
  have first := mem_FP_comp fw pairFst_mem_FP
  exact (witness_fp fx fa first).and (Board.eq_fp fw (pack_fp fa first))

theorem size {x a w : W} (q : validPacket x a w) :
    w.length ≤ 2*Shores.span x+10 := by
  have l := q.1.2.1.1
  have count : (bits (tags a (pairFst w))).length ≤ 8 := by
    rw [tags];split <;> decide
  have len := congrArg List.length q.2
  rw [pack,pair_length] at len;omega

theorem projection (x a : W) : (∃ w, validPacket x a w) ↔ yes x a :=
  ⟨fun ⟨w,p,_⟩ => ⟨_,p⟩,fun ⟨b,p⟩ => ⟨_,(packed x a b).mpr p⟩⟩

theorem complete_list {x a w : W} (p : validPacket x a w) (s t : Bool) :
    listed a w s t ↔ admits true x a s t (pairFst w) := by
  have l := p.1.1.trans p.1.2.1.1.symm
  rw [listed,tags,admits,and_iff_right p.1]
  by_cases e : leading a (pairFst w)
  · rw [ite_eq_left e]
    have yes := (Thread.leading_iff _ _ l).mp e
    cases s <;> cases t <;> simp [four,three,yes]
  · rw [ite_eq_right e]
    have no := mt (Thread.leading_iff _ _ l).mpr e
    cases s <;> cases t <;> simp [three,no]

theorem mandatory {x a w : W} (p : validPacket x a w) :
    listed a w false false ∧ listed a w false true ∧ listed a w true false ∧
      (listed a w true true ↔ a < pairFst w) := by
  simp only [complete_list p,admits,p.1,true_and,Bool.true_and,Bool.and_false,Bool.false_and]
  simp

theorem real_labels {x y a w : W} (b : compiled x y) (q : validPacket x a w) (s t : Bool)
    (hit : listed a w s t) : ∃ v, Stars.edge y (port true s t a) v :=
  (b.2.2 _ q.1.1 _ _ _).mpr ⟨_,(complete_list q s t).mp hit⟩

theorem terminal_packet {x h : W} (top : best x h) :
    (∀ w, validPacket x h w ↔ w=pair h (bits three)) ∧
    ∃! w, validPacket x h w := by
  have codeH : pack h h=pair h (bits three) := by
    have no : ¬leading h h := mt (Thread.leading_iff _ _ rfl).mp (lt_irrefl h)
    rw [pack,tags,ite_eq_right no]
  have only (w : W) : validPacket x h w ↔ w=pair h (bits three) := by
    constructor
    · rintro ⟨u,e⟩
      exact e.trans ((congrArg (pack h) (((terminal top).2.1 _).mp u)).trans codeH)
    · rintro rfl
      rw [← codeH,packed];exact ((terminal top).2.1 _).mpr rfl
  exact ⟨only,_,(only _).mpr rfl,fun w ok => (only w).mp ok⟩

/-- A fixed FP operation works at the exception without recognizing
that it is exceptional. It need not solve the task on other inputs. -/
def self (z : W) := pack (pairSnd z) (pairSnd z)

theorem self_fp : self ∈ FP := pack_fp pairSnd_mem_FP pairSnd_mem_FP
theorem self_test (x a : W) :
    validPacket x a (self (pair x a)) ↔ candidate x a := by
  rw [self,pairSnd_pair,packed,witness]
  exact ⟨fun h => h.2.1,fun c => ⟨c.1,c,le_rfl⟩⟩

theorem cannot_skip {x y h : W} (b : compiled x y) (top : best x h)
    (w : W) (p : validPacket x h w) :
    pairFst w=h ∧ pairSnd w=[false,false,false,true,true,false] ∧
    listed h w false true ∧ (∃ z, Stars.edge y (port true false true h) z) ∧
    ¬listed h w true true ∧
    (∀ s t, listed h w s t ↔ Stars.live y (port true s t h)) := by
  have e := ((terminal top).2.1 _).mp p.1
  have bytes := ((terminal_packet top).1 w).mp p
  refine ⟨e,by rw [bytes,pairSnd_pair];rfl,(mandatory p).2.1,real_labels b p _ _ (mandatory p).2.1,
    fun bad => ?_,fun s t => ?_⟩
  · have lt := (mandatory p).2.2.2.mp bad;rw [e] at lt;exact lt_irrefl _ lt
  · rw [complete_list p,e,b.2.2 h top.1.1,all_at_once top]

end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.valid_fp
#print axioms BarrierRoundTrip.Positive.projection
#print axioms BarrierRoundTrip.Positive.mandatory
#print axioms BarrierRoundTrip.Positive.terminal_packet
#print axioms BarrierRoundTrip.Positive.self_test
#print axioms BarrierRoundTrip.Positive.cannot_skip

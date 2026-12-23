import ThirdTailParse
import ThirdTailLive

/-! The upper direction is semantic. If another legal two-address-bit
word still matched after the critical read, a genuine switch witness
on the reference word could be transferred to that word. This
contradicts closure at precisely its proposed address. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT LivePairs SecondExchange BarrierRoundTrip
open Weave.OddCube (origin add)
open scoped Classical
noncomputable section
variable {a y w : Bits} {f ψ : CNF}

def widthTwo (y : Bits) := (pairSnd y).length=2
def regular (y : Bits) := widthTwo y ∧ ∀ a : Bits, a.length=2 → Static.valid y a

theorem canonical (width : widthTwo y) (ok : Circuit.completeAt y a) :
    a.length=2 ∧ ∃ ψ : CNF, y=pairWord ψ ∧ ψ.Is3CNF := by
  have len := (Stars.address_length (show Stars.vertex y a from ok.1.1)).symm.trans width
  have seen : ThreeSAT.Witness (pairFst y) (Pinned.easy++a) := (ok.1.2.2 none).1
  obtain ⟨⟨τ,h,_,_⟩,syn⟩ := seen
  refine ⟨len,τ,?_,(ThreeSAT.Syntax.encode_mem_language_iff _).mp ?_⟩
  · have e := ok.1.1
    rw [h,len] at e
    exact e.symm
  · rwa [←h]

theorem switch_word (sat : f.Satisfiable) (len : a.length=2) :
    ∃ w, ThreeSAT.Witness (pairFst (pairWord (old (π0 f) (room f)))) w ∧ Stars.stem a <+: w := by
  have v := Screen.table true f len
  have p : Stars.live (base f) a :=
    (Circuit.on_linked (Screen.shape true f).1 v.1.1).1.mp
      (v.2.1.mpr ⟨rfl,sat⟩)
  obtain ⟨u,_,e⟩ := p
  rw [←original]
  exact ⟨u,e⟩

theorem incompatible (ok : Circuit.completeAt y a)
    (h : ThreeSAT.Witness (pairFst y) w) (p : Stars.stem a <+: w) : False := by
  have hit : LivePairs.yes (cell (Static.base y) (Static.main a) (e origin) (e Pinned.switch)) := by
    refine ⟨w,h,?_⟩
    change Static.main a (e origin) (e Pinned.switch) <+: w
    simp only [Static.main,Static.rows,Pinned.make,Equiv.symm_apply_apply]
    exact p
  have eq := (((Circuit.named_at y a).mp ok).2.1 (e origin)).2 (e Pinned.switch) |>.mp hit
  exact (by decide : Pinned.switch ≠ origin) (e.injective eq)

theorem initial_six (p : Stars.stem a <+: w) (i : ℕ) (l : i<6) :
    Assignment.get w i=Assignment.get (Pinned.easy++a) i := by
  obtain ⟨v,rfl⟩ := p
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with h|h|h|h|h|h <;>
    subst i <;> rfl

theorem compatible_tail {τ : CNF} (syn : τ.Is3CNF) (len : τ.encode.length<26)
    (p : Stars.stem a <+: w) (ok : CNF.eval (Pinned.easy++a) τ=true) : CNF.eval w τ=true := by
  rw [←CNF.evalTotal_get_internal] at ok ⊢
  refine Eq.trans (b:=CNF.evalTotal (Assignment.get (Pinned.easy++a)) τ) ?_ ok
  apply CNF.evalTotal_eq_of_agree_internal
  intro c mem l z
  exact initial_six p _ (small syn len c mem l z)

theorem transfer (sat : f.Satisfiable) (len : a.length=2)
    (ok : Circuit.completeAt (pairWord ψ) a) (syn : ψ.Is3CNF)
    (width : (pairWord ψ).length=(pairWord (old (π0 f) (room f))).length)
    (eq : agrees (pairWord (old (π0 f) (room f))) (pairWord ψ) (cut f+1)) : False := by
  obtain ⟨τ,h,g,q,z,d⟩ := split_tail (legal f) syn width eq
  obtain ⟨l,rest,rfl,short,cap⟩ := parse_tail g q d
  obtain ⟨u,wit,p⟩ := switch_word sat len
  obtain ⟨bound,value,_⟩ := extract wit
  rw [free] at value
  have diag : ThreeSAT.Witness (pairFst (pairWord ψ)) (Pinned.easy++a) := (ok.1.2.2 none).1
  have done := (extract diag).2.1
  rw [h,CNF.eval_append,Bool.and_eq_true,CNF.eval_cons,Bool.and_eq_true] at done
  apply incompatible ok _ p
  apply give syn
  · rw [pairWord,pairWord,pair_length,pair_length] at width
    omega
  · rw [h,CNF.eval_append,value,Bool.true_and,CNF.eval_cons,tautology,Bool.true_and]
    exact compatible_tail short cap p done.2.2

theorem cutoff (sat : f.Satisfiable) (width : widthTwo y)
    (len : y.length=(base f).length) (a : agrees (base f) y (cut f+1)) :
    y∉Circuit.closed := by
  rintro ⟨key,ok⟩
  obtain ⟨two,ψ,rfl,syn⟩ := canonical width ok
  rw [original] at len a
  exact transfer sat two ok syn len a

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.transfer
#print axioms Elevator.Third.Tail.cutoff

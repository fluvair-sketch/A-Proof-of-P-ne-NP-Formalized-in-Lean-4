import ResiduePanel

/-! The parity question is asked on the actual public panel. Advice
may depend on its full length. Reading a single crossing makes one
ordinary query after FP preprocessing of the panel and the time slot. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open Spot.Free (board)
open Polynomial (X)
def parityBoard (A : BooleanOracle) : Language := decode ⁻¹' language A
def depthAt (z : W) := 4*(decode z).length
def first (v : W) := true::false::pair (decode (pairFst v)) (pairSnd v)
def localCall (v : W) :=
  if (pairSnd v).length=depthAt (pairFst v) then first v else []
def question (A : BooleanOracle) : Language := {v | A (localCall v)=true}

theorem silent (U B : BooleanOracle) : close U B []=false := by
  have e : ¬∃ D b x, ([]:W)=ask D b x := by rintro ⟨d,b,v,h⟩;cases h
  rw [open_at,standard [] e]

theorem fast :
    UnaryFn depthAt ∧ localCall∈FP ∧ first∈FP := by
  have d := mem_FP_comp pairFst_mem_FP public_fp
  have l : UnaryFn depthAt := (UnaryFn.const 4).mul (UnaryFn.length public_fp)
  have t := FPPred.eq UnaryFn.index (l.comp pairFst_mem_FP)
  have f : first∈FP := Cobham.appendFn_mem_FP (constFn_mem_FP [true,false])
    (mem_FP_pair d pairSnd_mem_FP)
  exact ⟨l,t.ite_mem_FP f (constFn_mem_FP _),f⟩

theorem queried (A : BooleanOracle) : question A∈det A :=
  OracleControl.join A fast.2.1 (fun _ => Iff.rfl)

theorem answer_at (z a : W) :
    pair z a∈question (close U B) ↔ a.length=depthAt z ∧ openCell (close U B) (decode z) a=true := by
  simp only [question,Set.mem_ofPred_eq,localCall,first,pairFst_pair,pairSnd_pair,openCell]
  split
  · rename_i h;exact (and_iff_right h).symm
  rename_i h
  simp [silent,h]

theorem public_class (U B : BooleanOracle) :
    parityBoard (close U B)∈modClass 2 (close U B) := by
  let A := close U B
  have l : UnaryFn depthAt := fast.1
  obtain ⟨p,t⟩ := Cobham.output_length_poly_of_mem_FP l.mem_FP
  refine ⟨_,queried _,_,id_mem_FP,0,p,fun z => ?_⟩
  have k := t z
  rw [List.length_replicate] at k
  have eq (R : W → Prop)
      (w : ∀ a, R a ↔ a.length=depthAt z ∧ openCell A (decode z) a=true) :
      total 0 p z R=count A (decode z) := by
    unfold total count
    congr 1
    ext v
    rw [mem_filter,mem_filter,choose,w,Expo.mem,Polynomial.eval_zero]
    exact and_iff_right_of_imp (fun t => ⟨Nat.zero_le _,t.1.trans_le k⟩)
  simp only [id_eq]
  rw [eq _ (answer_at z)]
  simp only [parityBoard,Set.mem_preimage,language,Set.mem_ofPred_eq,odd,decide_eq_true_eq]
  change count A (decode z)%2=1 ↔ _
  omega

theorem project {V : Language} (e : det A=reducible A) (v : V∈det A) :
    (decode ⁻¹' V)∈det A := by
  obtain ⟨f,t,q⟩ := (show V∈reducible A from e ▸ v)
  exact OracleControl.join A (mem_FP_comp public_fp t) fun i => q (decode i)

def withPanel (u : W) := pair (board (pairFst u)) (pairSnd u)
theorem supplied : withPanel∈FP := by
  have h := mem_FP_pair (mem_FP_comp pairFst_mem_FP Spot.Free.board_fp) pairSnd_mem_FP
  exact h

theorem raw_hard (s : strong A) {V : Language} (v : V∈det A) (p : Polynomial ℕ) :
    ∃ K, ∀ n≥K, ∀ a : W, a.length≤p.eval (42*n+54) →
     2^n<8*((Expo.widthSet n).filter fun x =>
       ¬(pair (board x) a∈V ↔ board x∈parityBoard A)).card := by
  obtain ⟨k,t⟩ := advised s v supplied (p.comp (42*X+54))
  refine ⟨k,fun n b a l => ?_⟩
  have j := t n b a (by simpa using l)
  apply j.trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x h
  obtain ⟨u,g⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨u,?_⟩
  simpa only [withPanel,pairFst_pair,pairSnd_pair,parityBoard,Set.mem_preimage,key] using g

theorem panel_lost (s : strong A) : parityBoard A∉advice A := by
  rintro ⟨V,v,p,a,r,m⟩
  obtain ⟨k,t⟩ := raw_hard s v p
  let z := 42*k+54
  have y := t k le_rfl (a z) (r z)
  have h : ((Expo.widthSet k).filter fun x =>
      ¬(pair (board x) (a z)∈V ↔ board x∈parityBoard A))=∅ := by
    apply filter_eq_empty_iff.mpr
    intro x f
    have e := m (board x)
    rw [footprint,Expo.mem.mp f] at e
    exact not_not.mpr e
  rw [h,card_empty,mul_zero] at y
  exact Nat.not_lt_zero _ y

end
end KnotRoundTrip.Next.Residue

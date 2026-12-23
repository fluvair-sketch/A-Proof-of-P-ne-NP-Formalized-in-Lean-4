import OwnSliceCritical
import OwnSliceReturn
import OwnSliceNarrow

/-! At each of a cubic number of physical times, a single full
word of the original worker is indispensable. This is a lower bound
on every row obstruction, not just some specially ordered list. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {j t s : ℕ} (A : TM j) (x : Qualified A)

private theorem step_at {M : TM 1} {i : ℕ} {c z y : Cfg 1 M.Q}
    (p : M.reachesIn i c z) (r : M.reachesIn (i+1) c y) : M.step z=some y := by
  obtain ⟨u,path,tail⟩ := TM.reachesIn_split_internal (a:=i) (b:=1) r
  have e := TM.reachesIn_right_unique p path
  subst u
  obtain ⟨v,m,h⟩ := TM.reachesIn_succ_iff.mp tail
  rwa [←TM.reachesIn_zero_iff.mp h]

theorem exact_row {z : Cfg 1 (machine A).toTM.Q} (setup : Prepared A x t)
    (pre : (machine A).toTM.reachesIn t (packet A x).cfg z)
    (faithful : ∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z) :
    ∃ r, Critical A x t r := by
  obtain ⟨R,y,C,G,e,small,guard⟩ := setup
  refine point A x pre (step_at pre e.path) small ?_
  intro r bad
  obtain ⟨m,v,dec,_,color,w,o,old⟩ := narrowAt e guard pre r bad
  have same := faithful m color
  have vals : v=fields z y := by
    funext i
    cases i with
    | inl i => exact old i
    | inr i => cases i;exact w;exact o
  rw [same,vals] at dec
  exact dec

theorem full {cf : Cfg j A.Q}
    (source : A.reachesIn t (A.initCfg ((family A).packet x)) cf)
    (prep : ∀ r<stopAt A x t, Prepared A x r) (freq : s∈returnTimes A x t) :
    ∃ r, Critical A x s r := by
  obtain ⟨a,z,pre,agree,_⟩ := return_mem A x source freq
  exact exact_row A x (prep _ a) pre agree

theorem many (large : 2≤t) : t^2≤(returnTimes A x t).card*2 := by
  rw [return_count,pow_two,Nat.mul_assoc]
  have h : 3≤3*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have a := Nat.mul_le_mul_right (t*(t-1)) h
  apply le_trans _ a
  rw [←Nat.mul_assoc,Nat.mul_comm 3 t,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

def Collection (K : ℕ) :=
  ∃ (D : Finset ℕ) (S : Finset Bits),
    (length A x)^3≤K*D.card ∧ D.card=S.card ∧
    (∀ i∈D, ∃ r∈S, Critical A x i r) ∧
    (∀ r∈S, ∃ i∈D, Critical A x i r) ∧
    (∀ T : Finset Bits, ¬Shore.fits ((family A).packet x) T → S⊆T) ∧
    ∀ F, reply ((family A).packet x) F →
      ∀ r∈S, ∃ G, Only A x r G ∧ F G.encode=r

theorem collect {K : ℕ} {D : Finset ℕ} (money : (length A x)^3≤K*D.card)
    (critical : ∀ i∈D, ∃ r, Critical A x i r) : Collection A x K := by
  have pick (i : ℕ) : ∃ r, i∈D → Critical A x i r := by
    by_cases h : i∈D
    · obtain ⟨r,e⟩ := critical i h
      exact ⟨r,fun _ => e⟩
    exact ⟨[],fun p => (h p).elim⟩
  choose r test using pick
  have inj : Set.InjOn r ↑D := by
    intro i hi k hk eq
    have first := decoded A x (test i hi)
    rw [eq] at first
    exact unique first (decoded A x (test k hk))
  have all (v : Bits) (h : v∈D.image r) : ∃ i∈D, Critical A x i v := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,hi,test i hi⟩
  refine ⟨D,D.image r,money,(Finset.card_image_of_injOn inj).symm,
    fun i h => ⟨r i,Finset.mem_image_of_mem r h,test i h⟩,all,?_,?_⟩
  · intro T no v hv
    obtain ⟨_,_,crit⟩ := all v hv
    exact compulsory A x crit no
  intro F h v hv
  obtain ⟨_,_,_,_,G,_,_,_,only⟩ := all v hv
  exact ⟨G,only,forced A x h only⟩

theorem essential (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x → Collection A x K := by
  obtain ⟨K,N,p,all⟩ := plan A active
  refine ⟨K*2,N,by positivity,fun x l => ?_⟩
  obtain ⟨t,L,price,⟨f,run⟩,ready⟩ := all x l
  apply collect A x (D:=returnTimes A x t) _ (fun _ h => full A x run ready h)
  rw [Nat.mul_assoc,Nat.mul_comm 2]
  exact price.trans (Nat.mul_le_mul_left _ (many A x L))

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.exact_row
#print axioms CoastlineQ.Own.Slice.essential

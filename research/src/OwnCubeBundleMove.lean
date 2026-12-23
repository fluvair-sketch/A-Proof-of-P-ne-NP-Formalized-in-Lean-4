import OwnCubeBundlePack

/-! Request one real failed row while retaining the option to
complete the entire history inside a single minimal obstruction.
When no such request is feasible we call the old global refuter.
Its ordinary correctness is retained even on unrelated inputs. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p u v c r : W} {S : List W} {R H : W → W}

def addRow (u r : W) := pair (page u) (pair (true::pairFst (pairSnd u)) (r++data u))
def request (p : W) (S : List W) (c : W) := pair (pack p S) c
def output (H : W → W) (p : W) (S : List W) (c : W) := H (request p S c)
def Ordinary (H : W → W) := ∀ p∈Shore.dom, ∀ S c,
  ¬Coast.Good Shore.body Shore.width p c ↔ Coast.Miss Shore.body Shore.width p c (output H p S c)
def Preserves (H : W → W) :=
  ∀ p S, Extend p S → ∀ c : W, c.length≤p.length^3 →
    let r := output H p S c
    ¬demand p c r ∧ Extend p (r::S)

def viable (u c r : W) :=
  r.length=Shore.width (page u) ∧ ¬demand (page u) c r ∧ Possible (addRow u r)

def ask : Language := {z | viable (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)}

theorem updated (p r : W) (S : List W) : addRow (pack p S) r=pack p (r::S) := by
  simp only [addRow,page,data,pack,pairSnd_pair,pairFst_pair,List.length_cons,
    List.replicate_succ,List.flatten_cons]

theorem Extend.typed (h : Extend p S) : widthOK p S := by
  obtain ⟨T,core,sub⟩ := h
  exact fun v m => core.typed v (sub (List.mem_toFinset.mpr m))

theorem from_row (h : Extend p S) (short : c.length≤p.length^3) :
    ∃ r, viable (pack p S) c r := by
  obtain ⟨T,core,sub⟩ := h
  have bad : ∃ r∈T, ¬demand p c r := by
    by_contra! no
    exact core.whole ⟨c,short,fun _ m => no _ (Finset.mem_toList.mp m)⟩
  obtain ⟨z,m,miss⟩ := bad
  have next : Extend p (z::S) := ⟨T,core,by rw [List.toFinset_cons];exact Finset.insert_subset m sub⟩
  refine ⟨z,?_⟩
  rw [viable,page_pack,updated,extend_iff next.typed]
  exact ⟨core.typed _ m,miss,next⟩

private theorem check (u c r : W) : pair (pair u c) r∈ask ↔ viable u c r := by
  simp only [ask,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

private theorem add_fp {U V : W → W} (a : U∈FP) (b : V∈FP) :
    (fun z => addRow (U z) (V z))∈FP := by
  have old := mem_FP_comp a pairSnd_mem_FP
  have first := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (mem_FP_comp old pairFst_mem_FP)
  have next := Cobham.appendFn_mem_FP b (mem_FP_comp old pairSnd_mem_FP)
  exact mem_FP_pair (mem_FP_comp a pairFst_mem_FP) (mem_FP_pair first next)

private theorem fast (possible : FPPred (fun u => Possible u)) : ask∈Complexity.P := by
  obtain ⟨_,h⟩ := Shore.contract
  have read : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  have u := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have p := mem_FP_comp u pairFst_mem_FP
  have size := FPPred.eq UnaryFn.index ((uniformCompactRowLength_unary 2).comp p)
  have test := read.comp (mem_FP_pair (mem_FP_pair p c) pairSnd_mem_FP)
  exact (size.and (test.not.and (possible.comp (add_fp u pairSnd_mem_FP)))).mem_P

theorem choose (eq : Complexity.P=Complexity.NP) (possible : FPPred (fun u => Possible u))
    (cheap : R∈FP) (audit : Crossing.contest R) :
    ∃ H∈FP, Ordinary H ∧ Preserves H := by
  obtain ⟨q,contract⟩ := Shore.contract
  have pred : FPPred (fun z => z∈ask) := exists_decisionFn_of_mem_P (fast possible)
  obtain ⟨G,fg,select⟩ := ReturnSearch.selector eq q (fast possible)
  let fallback := fun z => R (pair (page (pairFst z)) (pairSnd z))
  have old : fallback∈FP := mem_FP_comp
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP) cheap
  let H := fun v => if pair v (G v)∈ask then G v else fallback v
  have fh : H∈FP := (pred.comp (mem_FP_pair id_mem_FP fg)).ite_mem_FP fg old
  have yes (p : W) (S : List W) (c : W)
      (ok : pair (request p S c) (G (request p S c))∈ask) :
      viable (pack p S) c (output H p S c) := by
    rw [output,show H (request p S c)=G (request p S c) from ite_eq_left ok]
    exact (check _ _ _).mp ok
  refine ⟨H,fh,?_,?_⟩
  · intro p valid S c
    by_cases h : pair (request p S c) (G (request p S c))∈ask
    · have y := yes p S c h
      rw [viable,page_pack] at y
      exact iff_of_true (fun all => y.2.1 (all _ y.1)) ⟨y.1,y.2.1⟩
    rw [output,show H (request p S c)=fallback (request p S c) from ite_eq_right h]
    simp only [fallback,request,pairFst_pair,pairSnd_pair,page_pack]
    exact audit p valid c
  intro p S extend c fee
  obtain ⟨r,sol⟩ := from_row extend fee
  have room : p.length≤(request p S c).length := by
    simp only [request,pack,pair_length];omega
  have size := sol.1
  rw [page_pack] at size
  have enough : request p S c∈polyExistsLang q ask :=
    mem_polyExistsLang.mpr ⟨r,size.trans_le ((contract.bound p).trans
      (polynomial_eval_mono_nat q room)),(check _ _ _).mpr sol⟩
  have chosen := yes p S c (select _ enough).2
  rw [viable,page_pack,updated] at chosen
  have types : widthOK p (output H p S c::S) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|l
    · exact chosen.1
    exact extend.typed _ l
  exact ⟨chosen.2.1,(extend_iff types).mp chosen.2.2⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.from_row
#print axioms CoastlineQ.Own.Cube.Bundle.choose

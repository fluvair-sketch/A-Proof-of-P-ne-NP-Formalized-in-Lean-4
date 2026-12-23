import PinnedGate

/-! Split the flat Cook--Levin instance into a part independent of the
address, a consecutive block of input unit clauses, and an independent
tail. Indices are the library's actual mixed-radix indices. -/
namespace BarrierRoundTrip.TapeCuts
open Complexity Complexity.SAT Complexity.SAT.Tableau
noncomputable section
abbrev W := List Bool

def endPos (t h m : ℕ) := t+(h+m)+1
def cellAt (c t p : ℕ) (x : W) (tp j : ℕ) : Clause :=
  [Lit.pos (vCellF c t p 0 tp j (symIdx (initCellSym x tp j)))]

def variableAt (c t h m j : ℕ) : ℕ :=
  vCellF c t (endPos t h m) 0 0 (h+1+j) 0

def inputLit (c t h m j : ℕ) (b : Bool) : Lit :=
  Lit.pos (variableAt c t h m j + if b then 1 else 0)

def value (a : W) (j : ℕ) := (a[j]?).getD false

def mid (c t h : ℕ) (a : W) : CNF :=
  (List.range a.length).map fun j => [inputLit c t h a.length j (value a j)]

def cellsBefore (c t : ℕ) (u : W) (m : ℕ) : CNF :=
  (List.range (u.length+1)).map (cellAt c t (endPos t u.length m) u 0)

def cellsAfter (c t h m : ℕ) : CNF :=
  let p := endPos t h m
  (List.range (t+1)).map fun j => [Lit.pos (vCellF c t p 0 0 (h+1+m+j) 2)]

private theorem input_cells (c t : ℕ) (u a : W) :
    let p := endPos t u.length a.length
    (List.range (p+1)).map (cellAt c t p (u++a) 0) =
      cellsBefore c t u a.length ++ mid c t u.length a ++ cellsAfter c t u.length a.length := by
  let p := endPos t u.length a.length
  have hp : p+1 = (u.length+1+a.length)+(t+1) := by unfold p endPos;omega
  dsimp only
  rw [hp,List.range_add,List.range_add (n:=u.length+1),List.map_append,List.map_append]
  congr 1
  · congr 1
    · unfold cellsBefore
      apply List.map_congr_left
      intro j mem
      have le := List.mem_range.mp mem
      by_cases j0 : j = 0
      · subst j;rfl
      · simp only [cellAt,initCellSym,ite_eq_right j0,ite_eq_left rfl,List.map_append,
          List.getElem?_append_left (show j-1 < (u.map Γ.ofBool).length by
            rw [List.length_map];omega)]
    · rw [List.map_map]
      apply List.map_congr_left
      intro j mem
      have small := List.mem_range.mp mem
      have add : u.length+1+j-1 = u.length+j := by omega
      have nz : u.length+1+j ≠ 0 := by omega
      simp only [Function.comp_apply,cellAt,initCellSym,ite_eq_right nz,ite_eq_left rfl,add,
        List.map_append,List.getElem?_append_right (show (u.map Γ.ofBool).length ≤
          u.length+j by simp),List.length_map,Nat.add_sub_cancel_left,List.getElem?_map,
          List.getElem?_eq_getElem small,Option.map_some,Option.getD_some,inputLit,
          variableAt,value,vCellF,flatVar]
      cases a[j] <;> rfl
  · rw [List.map_map]
    apply List.map_congr_left
    intro j _
    have nz : u.length+1+a.length+j ≠ 0 := by omega
    have after : ((u++a).map Γ.ofBool).length ≤ u.length+1+a.length+j-1 := by
      rw [List.length_map,List.length_append];omega
    simp only [Function.comp_apply,cellAt,initCellSym,ite_eq_right nz,ite_eq_left rfl,
      List.getElem?_eq_none after,Option.getD_none]
    rfl

def startHead (N : NTM 1) (t p : ℕ) : CNF :=
  [Lit.pos (vStateF (Fintype.card N.Q) t p 0 (stateIdx N N.qstart))] ::
    (List.range 3).map (fun tp => [Lit.pos (vHeadF (Fintype.card N.Q) t p 0 tp 0)])

def startOther (c t p : ℕ) : CNF :=
  [1,2].flatMap (fun tp => (List.range (p+1)).map (cellAt c t p [] tp))

theorem init_cut (N : NTM 1) (t : ℕ) (u a : W) :
    let c := Fintype.card N.Q
    let p := endPos t u.length a.length
    startClausesF N t (u++a) =
      startHead N t p ++ cellsBefore c t u a.length ++ mid c t u.length a ++
      cellsAfter c t u.length a.length ++ startOther c t p := by
  dsimp only
  rw [startClausesF,List.length_append]
  let c := Fintype.card N.Q
  let p := endPos t u.length a.length
  have other : [1,2].flatMap (fun tp => (List.range (p+1)).map (cellAt c t p (u++a) tp)) =
      startOther c t p := by
    have eq (tp : ℕ) (nz : tp ≠ 0) : cellAt c t p (u++a) tp = cellAt c t p [] tp := by
      funext j
      simp only [cellAt,initCellSym,ite_eq_right nz]
    simp only [startOther,List.flatMap_cons,List.flatMap_nil,eq 1 (by decide),eq 2 (by decide)]
  change startHead N t p ++
    ((List.range (p+1)).map (cellAt c t p (u++a) 0) ++
      [1,2].flatMap (fun tp => (List.range (p+1)).map (cellAt c t p (u++a) tp))) = _
  rw [other,input_cells]
  simp only [List.append_assoc,c,p]

def before (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) : CNF :=
  let c := Fintype.card N.Q
  let p := endPos t u.length m
  oneHotStatesF N t p ++ oneHotCellsF c t p ++ oneHotHeadsF c t p ++
    startHead N t p ++ cellsBefore c t u m

def after (N : NTM 1) (t h m : ℕ) : CNF :=
  let c := Fintype.card N.Q
  let p := endPos t h m
  cellsAfter c t h m ++ startOther c t p ++ frameClausesF c t p ++
    activeTransitionClausesF N t p ++ acceptClausesF N t p

theorem split (N : NTM 1) (t : ℕ) (u a : W) :
    tableauCNFFlat N t (u++a) =
      before N t u a.length ++ mid (Fintype.card N.Q) t u.length a ++ after N t u.length a.length := by
  rw [tableauCNFFlat,init_cut,List.length_append]
  simp only [before,after,endPos,List.append_assoc]

end
end BarrierRoundTrip.TapeCuts

#print axioms BarrierRoundTrip.TapeCuts.init_cut
#print axioms BarrierRoundTrip.TapeCuts.split

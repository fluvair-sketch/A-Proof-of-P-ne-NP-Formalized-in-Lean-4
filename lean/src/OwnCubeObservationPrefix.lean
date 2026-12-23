import OwnCubeObservationBarrier

/-! Preserving a prefix and allowing an arbitrary continuation.
The head may revisit the prefix. The timing conclusion applies
even to infeasible lists, with no assumed running time exponent. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Inspect
variable {p z : W} {S L P R B : List W} {T : Finset W} {k t : ℕ}
    {M : TM k} {F : W → W} {U : ℕ → ℕ}

theorem before (eq : S=L++R) (eq' : S=P++z::B) (short : P.length<L.length) : z∈L := by
  have atP := congrArg (fun Q : List W => Q[P.length]?) (eq.symm.trans eq')
  change (L++R)[P.length]?=(P++z::B)[P.length]? at atP
  rw [List.getElem?_append_left short,List.getElem?_append_right le_rfl,
    Nat.sub_self,List.getElem?_eq_getElem short] at atP
  have key : L[P.length]=z := Option.some.inj atP
  exact key ▸ (List.getElem_mem short)

theorem before_limit (h : Finished M F p S t)
    (eq : S=L++z::R) (stop : t≤cellAt p S L.length) :
    unread M p S t ∧ observed M p S t ⊆ L.toFinset := by
  constructor
  · by_contra all
    obtain ⟨i,_,j,b,_,_,_,head,slow⟩ := slots h all L z R eq
    omega
  intro r used
  obtain ⟨P,B,e,i,_,j,b,_,_,_,head,slow⟩ := actual_read h used
  apply List.mem_toFinset.mpr
  apply before eq e
  by_contra! late
  have rise : cellAt p S L.length≤cellAt p S P.length :=
    Nat.add_le_add_left (Nat.mul_le_mul_right (Shore.width p) late) _
  omega

theorem past_prefix (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (g : Core p T) (eq : S=L++z::R)
    (small : ¬Near p L.toFinset) :
    cellAt p S L.length<t := by
  by_contra! stop
  obtain ⟨gap,sub⟩ := before_limit h eq stop
  exact small ((near pick run h g gap).up sub)

theorem elapsed (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (g : Core p T)
    (eq : S=L++z::R) (high : ∀ K, Core p K → L.toFinset.card+1<K.card) :
    2*p.length+5+2*S.length+L.length*Shore.width p<t := by
  have below := past_prefix pick run h g eq (fun near' => by
    obtain ⟨K,core,r,sub⟩ := near'
    exact (high K core).not_ge ((Finset.card_le_card sub).trans (Finset.card_insert_le r _)))
  unfold cellAt Inspect.start at below
  omega

theorem in_every_core {C : Finset W} (core : Core p T) (hit : Hits p C)
    (dis : Disjoint C (forcedSet p)) :
    (forcedSet p).card+1≤T.card := by
  obtain ⟨z,m,out⟩ := hit _ core
  have ne : z∉forcedSet p := Finset.disjoint_left.mp dis out
  have bound := Finset.card_le_card (Finset.insert_subset m (all_cores core))
  rwa [Finset.card_insert_of_notMem ne] at bound

theorem when_small {C : Finset W} (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (g : Core p T) (hit : Hits p C)
    (dis : Disjoint C (forcedSet p))
    (short : S.toFinset.card<(forcedSet p).card) :
    ¬unread M p S t ∧ ∀ L x R, S=L++x::R → cellAt p S L.length<t := by
  apply scan pick run h g
  intro n
  have bound := n.count ((forcedSet p).card+1) (fun _ core => in_every_core core hit dis)
  omega

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.before_limit
#print axioms CoastlineQ.Own.Cube.Observation.past_prefix
#print axioms CoastlineQ.Own.Cube.Observation.elapsed
#print axioms CoastlineQ.Own.Cube.Observation.when_small

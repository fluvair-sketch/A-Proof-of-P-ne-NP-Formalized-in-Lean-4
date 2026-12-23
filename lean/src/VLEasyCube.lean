import VLEasyWires

/-!
Add the same list of potential addresses to every member of the cube.
The stamp depends on m alone. It is a conjunction of tautologies, and
it enables a uniform FP reader even on this entire lower-bound family.
-/
namespace VerifierLift.Control
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables VerifierLift.Hybrid VerifierLift.Registers
open Parity (F Aff)
variable {L m q k : ℕ}

def menu (m : ℕ) := (addresses m).flatMap exampleWord
def cubeWord (v : Bits m) := label (menu m) (form v)

theorem menu_contains (a : Addr m) :
    ∃ u w, menu m = u ++ (exampleWord a ++ w) := by
  have ha : a ∈ addresses m := by simp [addresses]
  obtain ⟨l,r,eq⟩ := List.append_of_mem ha
  exact ⟨l.flatMap exampleWord,r.flatMap exampleWord,
    by rw [menu,eq,List.flatMap_append,List.flatMap_cons]⟩

theorem menu_length (m : ℕ) : (menu m).length = m^3 * (6*m+3) := by
  have aux (l : List (Addr m)) :
      (l.flatMap exampleWord).length = l.length * (6*m+3) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,exampleWord,List.length_ofFn,var_size,
        ih,List.length_cons]
      ring
  rw [menu,aux,addresses,Finset.length_toList,Finset.card_univ,addr_count]

theorem cube_length (hm : 0 < m) (v : Bits m) : (cubeWord v).length ≤ 1296*m^4 := by
  rw [cubeWord,total_len,menu_length]
  have bound := lengths hm v
  unfold encoded at bound
  have mass : 14*(m^3*(6*m+3)) ≤ 272*m^4 := by
    calc
      _ ≤ 14*(m^3*(9*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 126*m^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  omega

theorem uniform_length (v : Bits m) : (cubeWord v).length = (cubeWord (0:Bits m)).length := by
  rw [cubeWord,cubeWord,total_len,total_len]
  exact congrArg (14*(menu m).length + ·) (same_length v)

private def short (m : ℕ) (c : Clause) := ∀ l ∈ c, Lit.var l < Fintype.card (Var m)

private theorem triple (a b c : Var m) (i j h : Bool) :
    short m [lit a i,lit b j,lit c h] := by
  intro l mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (Fintype.equivFin (Var m) a).isLt
  · exact (Fintype.equivFin (Var m) b).isLt
  · exact (Fintype.equivFin (Var m) c).isLt

theorem covers_vars (v : Bits m) (a : Addr m) :
    ∀ i ∈ Area.used (form v), i < (exampleWord a).length := by
  have small : ∀ c ∈ form v, short m c := by
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · obtain ⟨⟨r,(_|_)|i|⟨i,j⟩⟩,_,rfl⟩ := List.mem_map.mp h <;>
        exact triple _ _ _ _ _ _
    obtain ⟨t,_,mem⟩ := List.mem_flatMap.mp h
    unfold pairC at mem
    split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem <;>
      rcases mem with rfl|rfl <;> exact triple _ _ _ _ _ _
  intro i hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  obtain ⟨c,hc,mem⟩ := List.mem_flatten.mp hl
  rw [exampleWord,List.length_ofFn]
  exact small c hc _ mem

theorem cube_evidence (v : Bits m) : cubeWord v ∈ ThreeSAT.language → v ≠ 0 := by
  intro yes
  obtain ⟨w,hw⟩ := (ThreeSAT.mem_language_iff_witness _).mp yes
  have ok := ((witness_iff (form_ok v) (menu m) w).mp hw).2
  have h := (form_iff w v).mp ok
  obtain ⟨a,ha⟩ := exists_address h.1
  exact fun hz => h.2 a ha (congrFun hz a)

theorem cube_easy (v : Bits m) : cubeWord v ∈ easy ↔ v ≠ 0 := by
  refine ⟨fun h => cube_evidence v (sound h),fun nz => ?_⟩
  have act : ∃ a, v a ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  obtain ⟨a,ha⟩ := act
  obtain ⟨u,w,menuEq⟩ := menu_contains a
  have sat : CNF.eval (exampleWord a) (form v) = true := by
    apply (form_iff _ _).mpr
    exact ⟨(works a).1,fun b hb => (Registers.single (works a).1 (works a).2 hb) ▸ ha⟩
  rw [cubeWord,menuEq]
  exact available u _ w (form_ok v) sat (covers_vars v a)

theorem cube_same (v : Bits m) :
    tensor (feasible (cubeWord v)) = Source.allSlices (cubeWord v) ∧
      ∀ L, row L (cubeWord v) = tab L (cubeWord v) :=
  same (fun h => (cube_easy v).mpr (cube_evidence v h))

theorem cube_affine (m L : ℕ) : Aff (fun v : Bits m => tape L (cubeWord v)) := by
  refine to_tape (f:=fun v : Bits m => cubeWord v) ?_ uniform_length L
  have eq : (fun v : Bits m => cubeWord v) = fun v =>
      prefixCode (menu m) ++ ((base m).encode ++ CNF.encode
        ((addresses m).flatMap fun a => pairC a (v a))) := by
    funext v
    rw [cubeWord,joined,form,CNF.encode_append]
  rw [eq]
  exact Hybrid.join (fixed _) (Hybrid.join (fixed _) (data_fields _) (fun _ => rfl)) (fun _ => rfl)

private theorem coordinate (w : Word) :
    Aff (fun v : Bits m => if ThreeSAT.Witness (cubeWord v) w then (1:F) else 0) := by
  by_cases ok : w.length ≤ (cubeWord (0:Bits m)).length+1 ∧ CNF.eval w (base m) = true
  · obtain ⟨a,ha⟩ := exists_address ok.2
    have test (v : Bits m) : ThreeSAT.Witness (cubeWord v) w ↔ v a ≠ 0 := by
      rw [cubeWord,witness_iff (form_ok v),form_iff]
      have len : w.length ≤ (cubeWord v).length+1 := by rw [uniform_length v];exact ok.1
      exact ⟨fun h => h.2.2 a ha,fun h =>
        ⟨len,ok.2,fun b hb => (Registers.single ok.2 ha hb) ▸ h⟩⟩
    simp_rw [test]
    exact one_bit a (fun b => if b ≠ 0 then 1 else 0)
  · have none (v : Bits m) : ¬ ThreeSAT.Witness (cubeWord v) w := by
      intro h
      have e := (witness_iff (form_ok v) (menu m) w).mp h
      exact ok ⟨by rw [← uniform_length v];exact e.1,((form_iff _ _).mp e.2).1⟩
    intro x y
    simp [none]

theorem affine_inputs (A : Finset (Index L)) (m : ℕ) :
    Aff (fun v : Bits m => feed A (cubeWord v)) := by
  intro x y
  apply Prod.ext
  · funext a
    simp only [feed,Prod.fst_sub,Prod.fst_add,Pi.sub_apply,Pi.add_apply,(cube_same _).2]
    exact coordinate a.val.val x y
  · exact cube_affine m L x y

theorem cube_lower (hq : 15 ≤ q) (hm : 0 < m) (bound : 1296*m^4 ≤ L)
    {A : Finset (Index L)} (sol : Charge A q k) : m^3 ≤ k+1 := by
  obtain ⟨f,hf,ok⟩ := sol
  rw [← addr_count]
  apply Parity.cube (affine_inputs A m) hf
  intro v
  have e := ok (cubeWord v) ((cube_length hm v).trans bound)
  rw [(solved hq).1,cube_easy] at e
  exact not_iff_not.mp e

end
end VerifierLift.Control

import QuartetSystem

/-! The two guard clauses occur literally in the board. All printed windows below have the original physical width. An accepted row need agree with its supplying history only on the three observed coordinates. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {p : Key}
theorem intrinsic (g : j<Tandem.span z) (p : Key) :
    2<(text z).length+1 ∧ gateH j p<(text z).length+1 ∧ gateY j p<(text z).length+1 := by
  let c : Clause := [.negVar (gateH j p),⟨!p.2.2,2⟩,.pos (gateY j p)]
  have h : c∈board z := by
    refine List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨all_keys _,?_⟩,
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr g,?_⟩⟩
    · exact @decide_eq_true True (Classical.propDecidable _) trivial
    simp [block,c,gateH,gateY]
  have cap (l : Lit) (f : l∈c) : l.var<(text z).length+1 :=
    Nat.lt_succ_of_le (((Clause.var_le_maxVar f).trans
      (CNF.clause_maxVar_le_maxVar h)).trans (CNF.maxVar_le_encode_length _))
  exact ⟨cap ⟨!p.2.2,2⟩ (by simp [c]),cap (.negVar (gateH j p)) (by simp [c]),
    cap (.pos (gateY j p)) (by simp [c])⟩

def rightAt (i j : ℕ) (p : Key) : Window := (i,2,gateH j p)
theorem window (g : j<Tandem.span z) (p : Key) :
    fits z hub ∧ fits z (left j p) ∧ fits z (last j p) ∧ ∀ i<2, fits z (rightAt i j p) := by
  obtain ⟨t,u,v⟩ := intrinsic g p
  simp only [fits,hub,left,last,rightAt,marks,Finset.forall_mem_insert,Finset.mem_singleton]
  grind

theorem first_guard (g : j<Tandem.span z) (h : Local z F) (p : Key) (s : Fin 4) :
    F (left j p) s 0=p.1 → F (left j p) s 1=p.2.1 →
    F (left j p) s (gateH j p)=true := by
  let V := left j p
  have l : fits z V := (window g p).2.1
  obtain ⟨a,m,k⟩ := (accepted_iff l).mp (h.entries _ l s)
  have w : gateH j p∈marks V := by simp [V,left,marks]
  obtain ⟨u,v,q,_⟩ := at_cell p j (by decide : 1<4)
  have y := (valid_marked (q:=p) m ⟨_,w,u,v,q⟩ g).1.1
  intro d b
  exact (k _ w).symm.trans (y ⟨(k 0 (by simp [V,left,marks])).trans d,
    (k 1 (by simp [V,left,marks])).trans b⟩)
theorem second_guard (g : j<Tandem.span z) (h : Local z F) (p : Key) (s : Fin 4) :
    F (last j p) s (gateH j p)=true → F (last j p) s 2=p.2.2 →
    F (last j p) s (gateY j p)=true := by
  let V := last j p
  have l : fits z V := (window g p).2.2.1
  obtain ⟨a,m,k⟩ := (accepted_iff l).mp (h.entries _ l s)
  have w : gateH j p∈marks V := by simp [V,last,marks]
  obtain ⟨u,v,q,_⟩ := at_cell p j (by decide : 1<4)
  have y := (valid_marked (q:=p) m ⟨_,w,u,v,q⟩ g).1.2
  intro d b
  exact (k _ (by simp [V,last,marks] : gateY j p∈marks V)).symm.trans
    (y ((k _ w).trans d) ((k 2 (by simp [V,last,marks])).trans b))

end
end KnotRoundTrip.Next.AnyTicket.Quartet

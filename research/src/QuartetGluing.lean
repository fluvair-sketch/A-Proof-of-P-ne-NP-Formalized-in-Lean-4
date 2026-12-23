import QuartetNative

/-! The same four rows must be globally nameable only for a coherent realization. Local membership alone is kept separate. Verdict equivalence uses the printed constraints on all original physical addresses. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {p : Key}
abbrev Sheets := Fin 4 → TotalAssignment
def supported (z : W) (F : Family) (a : TotalAssignment) :=
  ∀ u, fits z u → ∃ s, ∀ i∈marks u, F u s i=a i
def glues (z : W) (F : Family) (R : Sheets) :=
  ∀ u, fits z u → ∃ m : Equiv.Perm (Fin 4), ∀ s, ∀ i∈marks u, F u (m s) i=R s i

theorem all_clauses (h : Local z F) (d : supported z F a) : ok z a := by
  apply (AnyTicket.check z a).mp
  apply rebuilt
  rw [Scope.back,ite_eq_left (asked z),Scope.checks,read_width]
  intro i l
  obtain ⟨t,rfl⟩ := Scope.all_questions l
  rw [Scope.piece,read_width]
  split
  · rfl
  rename_i p
  rw [CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_true,Scope.denied]
  intro v
  apply p
  apply (flag t).mpr
  have on := at_row (z:=z) t
  rw [Scope.decoded] at on
  let w : Window := (t.1.1,t.2.1.1,t.2.2.1)
  have f : fits z w := on
  obtain ⟨s,r⟩ := d w f
  obtain ⟨b,k,e⟩ := (accepted_iff f).mp (h.entries w f s)
  exact (support on).mpr ⟨b,k,(compatible (r:=Scope.forget t)
    (fun i q => (e i q).trans (r i q))).mpr v⟩
theorem all_real {R : Sheets} (h : Local z F) (d : glues z F R) (s) : ok z (R s) := by
  apply all_clauses h
  intro u f
  obtain ⟨m,g⟩ := d u f
  exact ⟨m s,g s⟩

def load (a : TotalAssignment) (j : ℕ) : ℕ :=
  ∑ q : Key, (a (gateY j q)).toNat
theorem mandatory (g : j<Tandem.span z) (v : ok z a) : a (gateY j (key a))=true := by
  obtain ⟨p,q⟩ := (v (key a) _ g).1
  exact q (p ⟨rfl,rfl⟩) rfl
theorem pays (g : j<Tandem.span z) (v : ok z a) : 1≤load a j := by
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun q : Key => (a (gateY j q)).toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (key a))
  rw [mandatory g v] at h
  exact h

theorem no_section (g : j<Tandem.span z) (h : optimal z F j) : ¬∃ a, supported z F a := by
  rintro ⟨a,d⟩
  have v := all_clauses h.1 d
  have q := (optimal_iff.mp h).2
  obtain ⟨s,o⟩ := d _ (window g (key a)).2.2.1
  have u := o (gateY j (key a)) (by simp [marks,last])
  rw [q,mandatory g v] at u
  contradiction

theorem ticks_sum (x : Obs) : ticks x=∑ s, (x s).toNat := by
  simp only [Fin.sum_univ_succ,ticks,←add_assoc,add_zero];rfl
theorem paid {R : Sheets} (g : j<Tandem.span z) (h : glues z F R) :
    cost F j=∑ s, load (R s) j := by
  have t (q : Key) :
      ticks (pick F (last j q) (gateY j q)) = ∑ s, (R s (gateY j q)).toNat := by
    obtain ⟨m,e⟩ := h _ (window g q).2.2.1
    rw [ticks_sum,←Equiv.sum_comp m]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg Bool.toNat (e s _ (by simp [marks,last] : gateY j q∈marks (last j q)))
  unfold cost load
  simp_rw [t]
  exact Finset.sum_comm

theorem bill {R : Sheets} (g : j<Tandem.span z) (l : Local z F) (h : glues z F R) :
    4≤cost F j := by
  rw [paid g h]
  have m := Finset.sum_le_sum (s:=Finset.univ)
    (f:=fun _ => 1) (g:=fun s => load (R s) j) (fun s _ => pays g (all_real l h s))
  simpa using m

end
end KnotRoundTrip.Next.AnyTicket.Quartet

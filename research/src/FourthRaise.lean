import FourthBoard

/-! The four controls can be extended to an actual satisfying assignment exactly when either one is down or the original instance is positive. This gives the original occupied-slot relation on the same generated board. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

def build (a u : TotalAssignment) (f : ℕ → ℕ → Bool) : TotalAssignment := fun i =>
  if i<6 then a i else if (i-6)%5=0 then u ((i-6)/5)
  else f ((i-6)/5) ((i-6)%5-1)
variable {f : ℕ → ℕ → Bool}
theorem front (t : i<6) : build a u f i=a i := ite_eq_left t
theorem value (a u : TotalAssignment) (f : ℕ → ℕ → Bool) (i : ℕ) :
    build a u f (datum i)=u i := by
  simp [build,datum,show ¬(6+5*i<6) by omega]
theorem aux (p : i<4) (a u : TotalAssignment) (f : ℕ → ℕ → Bool) (j : ℕ) :
    build a u f (wire j i)=f j i := by
  have h : ¬wire j i<6 := by unfold wire;omega
  have g : (wire j i-6)%5=i+1 := by unfold wire;omega
  have d : (wire j i-6)/5=j := by unfold wire;omega
  simp [build,h,g,d]
theorem unchanged (a u : TotalAssignment) (f : ℕ → ℕ → Bool) :
    high (build a u f) ↔ high a := Iff.rfl
def assign (a u : TotalAssignment) (z : W) (j : ℕ) : ℕ → Bool
  | 0 => a 0 && a 1
  | 1 => a 0 && a 1 && a 2
  | 2 => decide (high a)
  | _ => decide (high a ∧ u (letter z j 0).var≠(letter z j 0).sign)
def write (a u : TotalAssignment) (z : W) := build a u (assign a u z)
theorem writes (k : key a)
    (h : high a → Tandem.common (Tandem.formula z) (Tandem.span z) u) :
    ok z (write a u z) := by
  refine ⟨k,fun j l => ?_⟩
  simp only [valid,write,hit,value,aux (show 0<4 by decide),aux (show 1<4 by decide),
    aux (show 2<4 by decide),aux (show 3<4 by decide),front (show 0<6 by decide),
    front (show 1<6 by decide),front (show 2<6 by decide),front (show 3<6 by decide),
    assign,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun p q => ⟨p,q⟩,fun b r => ⟨b,r⟩,?_,?_,?_⟩
  · exact fun b c => ⟨b.1.1,b.1.2,b.2,c⟩
  · exact fun b => or_iff_not_imp_left.mpr fun t => ⟨b,t⟩
  rintro ⟨b,c⟩
  obtain ⟨i,w⟩ := h b j l
  fin_cases i
  · exact (c w).elim
  · exact .inl w
  · exact .inr w
theorem realize (k : key a) (t : high a → Tandem.test z) :
    ∃ b, ok z b ∧ ∀ i<6, b i=a i := by
  by_cases e : high a
  · obtain ⟨u,g⟩ := (Tandem.exact z).mpr (t e)
    exact ⟨write a u z,writes k (fun _ => g),fun _ q => front q⟩
  exact ⟨write a (fun _ => false) z,writes k (fun v => (e v).elim),fun _ q => front q⟩

theorem live (z : W) : text z∈ThreeSAT.language := by
  rw [text,ThreeSAT.encode_mem_language_iff,and_iff_right (typed _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  obtain ⟨a,t,_⟩ := realize (a:=fun _ => false) (z:=z) (by simp [key]) (by simp [high])
  exact ⟨_,(actual _ _).mpr t⟩
theorem four (z : W) : (∃ a, ok z a ∧ high a) ↔ Tandem.test z := by
  refine ⟨fun ⟨_,h,v⟩ => hard h v,fun h => ?_⟩
  obtain ⟨a,k,t⟩ := realize (a:=fun i => decide (i<4)) (by simp [key]) (fun _ => h)
  exact ⟨a,k,t 0 (by decide),t 1 (by decide),t 2 (by decide),t 3 (by decide)⟩

end
end KnotRoundTrip.Next.Fourth

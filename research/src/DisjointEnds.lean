import DisjointCarry

/-! The two endpoints lift genuine solutions of the two different
lower components. They keep all nonessential positions fixed. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

def limit (n : ℕ) (d : Bool) := if d then 2*n+1 else 0
def endTable (d : Bool) (ρ : Data) : Table :=
  fun i => if d then finish (ρ i) else beginAt (ρ i)
def endAt (n : ℕ) (ρ : Data) (d b : Bool) :=
  state n b (dataAt (limit n d)) (endTable d ρ)
def low (n : ℕ) (ρ : Data) (d : Bool) :=
  set (page n) false (endAt n ρ d true)

theorem header_low (e : 0<n) :
    Fibre.Top.held (page n) (low n ρ d) := by
  have u := physical (a₀:=dataAt (limit n d)) (W:=endTable d ρ) (b:=true) e
  refine ⟨previous u.1 _,⟨at_mode _ _ _,?_⟩,?_,?_,?_⟩
  · rw [low,payload];exact u.2.1.2
  · rw [low,payload];exact u.2.2.1
  · rw [low,payload];exact ctl e _ _ _
  rw [low,payload];exact u.2.2.2

theorem contains (l : i≤2*n) : dataAt (limit n d) i=d := by
  cases d <;> simp [dataAt,limit,l]
theorem source (l : i≤2*n) : low n ρ d (X n i)=d := by
  rw [low,away (show X n i≠Overall.N (page n) by rw [xloc];unfold N;omega),endAt,hit l,contains l]
theorem positions (e : 0<n) (l : i<3*n) : wires n (low n ρ d) i=endTable d ρ i := by
  have k (j) : F n j≠Overall.N (page n) := by rw [floc];unfold N;omega
  have u (j) : G n j≠Overall.N (page n) := by rw [gloc];unfold N;omega
  rw [wires,low,away (k _),away (u _),away (k _),away (u _)]
  exact word e l
theorem two_wires (e : 0<n) (l : i<3*n) :
    (low n ρ d (F n (2*i))=(!d) ∧
      (low n ρ d (F n (2*i))=false → low n ρ d (G n (2*i))=false)) ∧
    (low n ρ d (F n (2*i+1))=d ∧
      (low n ρ d (F n (2*i+1))=false → low n ρ d (G n (2*i+1))=false)) := by
  have k := positions (ρ:=ρ) (d:=d) e l
  unfold wires at k
  cases d <;> simp [endTable,beginAt,finish] at k ⊢ <;> grind

theorem actual (e : 0<n) : valid n false (low n ρ d) := by
  apply accepts _ _ (header_low e)
  · exact fun i q => (source q).trans (source (Nat.zero_le _)).symm
  intro i l
  have k := two_wires (ρ:=ρ) (d:=d) e (i:=i/2) (by omega)
  rw [value,source (Nat.zero_le _)]
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with v|v
  · have p : need d i=(!d) := by simp [need,direction,show i%2=0 by omega]
    rw [p,v];exact k.1
  have p : need d i=d := by simp [need,direction,show i%2=1 by omega]
  rw [p,v];exact k.2

theorem equal_upper (e : 0<n) :
    set (page n) true (low n ρ d)=endAt n ρ d true := by
  have q : endAt n ρ d true (Overall.N (page n))=true :=
    (physical e).2.1.1
  unfold low set
  rw [Function.update_idem]
  funext i
  by_cases e : i = Overall.N (page n)
  · subst i;exact (Function.update_self _ _ _).trans q.symm
  exact Function.update_of_ne e _ _
theorem reports (e : 0<n) (p : fixes n R) (d : Bool) (ρ : Data) :
    color n R (endAt n ρ d true)=d := by
  rw [←equal_upper e]
  exact (anchored e p (actual e)).trans (source (Nat.zero_le _))

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths

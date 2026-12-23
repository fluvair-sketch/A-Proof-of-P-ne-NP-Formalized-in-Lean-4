import QuartetWindows
import QuartetPair

/-! The public input is the same complete P board. A record family may choose different admissible triples in each window. Its new constraint is equality of all observable overlap counts. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev Family := Window → Fin 4 → TotalAssignment
def fits (z : W) (u : Window) :=
  ∀ i∈marks u, i<(text z).length+1
def pick (F : Family) (u : Window) (i : ℕ) : Obs := fun s => F u s i
def histogram (F : Family) (u : Window) (i j : ℕ) := joint (pick F u i) (pick F u j)
def accepted (z : W) (u : Window) (a : TotalAssignment) :=
  test z (query3 a u.1 u.2.1 u.2.2)
structure Local (z : W) (F : Family) : Prop where
  entries : ∀ u, fits z u → ∀ s, accepted z u (F u s)
  common : ∀ u v, fits z u → fits z v → ∀ i∈marks u ∩ marks v, ∀ j∈marks u ∩ marks v,
    histogram F u i j = histogram F v i j

variable {u' v' : Window} {e : Bool} {F : Family} {q : Key}
theorem accepted_iff (f : fits z u') : accepted z u' a ↔ compatibleWith z (marks u') a :=
  reading (f u'.1 (by simp [marks])) (f u'.2.1 (by simp [marks])) (f u'.2.2 (by simp [marks]))
theorem printed (f : fits z u') :
    accepted z u' a ↔ ∃ t : Scope.Probe (Scope.Arity.arity (text z)),
      Scope.forget t=query3 a u'.1 u'.2.1 u'.2.2 ∧
      Overall.observed (middle z) (Scope.site t) true := by
  constructor
  · intro k
    let m := fun i (b : i∈marks u') => ((⟨i,f _ b⟩ : Fin (Scope.Arity.arity (text z))),a i)
    let t := (m u'.1 (by simp [marks]),m u'.2.1 (by simp [marks]),m u'.2.2 (by simp [marks]))
    exact ⟨t,rfl,(flag _).mpr k⟩
  rintro ⟨t,g,d⟩
  have x := (flag t).mp d
  rw [g] at x
  exact x
def records (e : Bool) : Family := fun u s => read (plan e u s)
theorem local_records (e : Bool) (z : W) : Local z (records e) := by
  constructor
  · intro u f s
    exact (accepted_iff f).mpr ⟨_,histories e u s z,fun _ _ => rfl⟩
  intro u v _ _ i r j t
  obtain ⟨a,b⟩ := Finset.mem_inter.mp r
  obtain ⟨c,d⟩ := Finset.mem_inter.mp t
  funext l h
  exact same (both (e:=e) a a) (both (e:=e) b b) (both c c) (both d d)
    (both a c) (both b d) l h

def gateH (j : ℕ) (p : Key) := cell p j 1
def gateY (j : ℕ) (p : Key) := cell p j 2
def left (j : ℕ) (p : Key) : Window := (0,1,gateH j p)
def right (j : ℕ) (p : Key) : Window := (0,2,gateH j p)
def last (j : ℕ) (p : Key) : Window := (2,gateH j p,gateY j p)
def low (F : Family) (j : ℕ) := ∀ q s, F (last j q) s (gateY j q)=false
def cost (F : Family) (j : ℕ) := ∑ q ∈ Finset.univ, ticks (pick F (last j q) (gateY j q))
theorem free (e : Bool) (j : ℕ) : low (records e) j := by
  intro q s
  rw [records,gateY,address _ _ (by decide : 2<4)]
  rfl

theorem cost_zero (F : Family) (j : ℕ) : cost F j=0 ↔ low F j := by
  rw [cost,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h q s
    have t := h q (Finset.mem_univ _)
    simp only [ticks, Nat.add_eq_zero_iff,Bool.toNat_eq_zero] at t
    fin_cases s
    · exact t.1.1.1
    · exact t.1.1.2
    · exact t.1.2
    exact t.2
  intro k q _
  simp [ticks,pick,k q]

def optimal (z : W) (F : Family) (j : ℕ) :=
  Local z F ∧ ∀ G, Local z G → cost F j≤cost G j
theorem optimal_iff : optimal z F j ↔ Local z F ∧ low F j := by
  refine ⟨fun u => ⟨u.1,(cost_zero ..).mp (Nat.eq_zero_of_le_zero ?_)⟩,?_⟩
  · exact (u.2 _ (local_records false z)).trans_eq ((cost_zero ..).mpr (free _ _))
  rintro ⟨l,s⟩
  exact ⟨l,fun _ _ => ((cost_zero ..).mpr s).trans_le (Nat.zero_le _)⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet

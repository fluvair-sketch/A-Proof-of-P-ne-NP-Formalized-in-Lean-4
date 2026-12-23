import OwnBackCost
import OwnLineageWalkBuild
import OwnLineageConflict

/-! The deep support is chosen *once*. Its entries belong to
the intersection of all separately admissible programs, even
when a different program is selected at each old fact. -/
namespace CoastlineQ.Own.AllBack
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Backward Contest
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A) {τ L h b k : ℕ}

def constant (k : ℕ) :=
  rate k (Cone.factor A) (ConeRate.factor (Cone.base j) (machine A))

def support (τ h b : ℕ) :=
  Time.word A (length A x) τ∈layer (packet A x) (jointly (packet A x) b) h

theorem paid {D : RawCircuit}
    (base : candidate (packet A x) D) (pin : Cone.pinned A x D)
    (short : D.length≤k*((packet A x).w+1)) (held : Lock A x τ L)
    (wide : Time.ready j A≤length A x)
    (budget : (constant A k*total (length A x) h b)^2≤L) :
    support A x τ h b := by
  let P := packet A x
  let n := length A x
  let U := Cone.pool A x τ h
  obtain ⟨C,valid,t,sub,all⟩ := pool base U b
  have pinned : Cone.pinned A x C := fun i m a v fit read =>
    pin i m a v fit (sub i m a v read)
  have loc := Cone.follows A x τ h C pinned
  obtain ⟨G,g,l,hits⟩ := Box.single A x τ h valid pinned
  have pay : penalty n G.encode.length≤L := by
    have table := crude (Cone.base j) (machine A) P.w h
    have s := price (b:=b) short (Size.clock A x) (Cone.price A x τ h) table
    have size : G.length≤D.length+U.card*b+Box.price A x h :=
      l.trans (Nat.add_le_add_right t _)
    refine (charge (Size.clock A x) g.1).trans ((Nat.pow_le_pow_left ?_ 2).trans budget)
    exact le_trans (Nat.mul_le_mul_left 8192 (Nat.add_le_add_right
      (Nat.add_le_add_right size n) 1)) s
  have got := held.pair G g pay
  have fit := Time.fits A x wide _ held.time.2
  have y := (hits _ _ _ ink fit).mp got
  have center := Cone.root A x τ h wide held.time.2
  apply transfer (S:=allowed C) (R:=Cone.region A x τ h) (by rw [encoded];exact valid.2)
      loc _ center (y.2 h le_rfl center)
  intro z m good
  have mem := Cone.subset A x τ h 0 z m
  obtain ⟨i,q,a,v,e,_⟩ := Cone.fields A x τ h mem
  exact all z mem ⟨i,q,a,v,e⟩ good

/-- Both versions of the chain keep the two mandatory old
observations attached to the same physical row. The first statement
tracks the two fixed addresses. In the second one, the untracked
address can change when a false head observation must be pursued. -/
def evidence (τ h b : ℕ) :=
  Lineage.Ticket A x τ h (jointly (packet A x) b) ∧
  Nonempty (Lineage.Walk (packet A x) (jointly (packet A x) b)
    τ h (high (verdictAddr j)) ⟨Park.header A,ink⟩)

theorem witness (wide : Time.ready j A≤length A x) (time : τ<(packet A x).d)
    (s : support A x τ h b) : evidence A x τ h b := by
  have base := joint_closed (packet A x) b
  have q := Lineage.ticket A x wide time base s
  have ok := (Own.legal A x).2
  exact ⟨q,Lineage.walk ok.stateFits ok.space base q.1 time.le
    (Time.fits A x wide τ time) s q.2.1⟩

theorem priced (norm : Reset.marked A) :
    ∃ K N, ∀ x : Qualified A, N≤length A x → ∀ τ L h b,
      Lock A x τ L → (K*total (length A x) h b)^2≤L →
        support A x τ h b ∧ evidence A x τ h b := by
  obtain ⟨k,m,filters⟩ := pinned A norm
  refine ⟨constant A k,max m (Time.ready j A),fun x l τ L h b lock budget => ?_⟩
  obtain ⟨a,w⟩ := max_le_iff.mp l
  obtain ⟨D,g,p,f⟩ := filters x a
  have s := paid A x g p f lock w budget
  exact ⟨s,witness A x w lock.time.2 s⟩

end
end CoastlineQ.Own.AllBack
#print axioms CoastlineQ.Own.AllBack.paid
#print axioms CoastlineQ.Own.AllBack.witness
#print axioms CoastlineQ.Own.AllBack.priced

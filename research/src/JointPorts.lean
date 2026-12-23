import JointDiagonal

/-! Convert the old raw Boolean interface and every extension request
on the old guarded panel to a masked spike query. The other port is
open for a second object on the same hidden word. -/
namespace BarrierRoundTrip.Joint
open Complexity MvPolynomial
open ExtensionBound (vertex)
open Weave.OddCube (Corner)
open ProjectedDensity (Witness)
open scoped Classical
noncomputable section

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

def cell (K : ι → Type) [∀ i, Field (K i)] (i : ι) (r s : Corner) {n : ℕ} (w : Witness n) :
    Request K :=
  .probe n i (vertex w) (fun b _ => if s=HiddenPanel.route b r then 1 else 0)
    (fun z => decide (z=1))

theorem cell_eq (i : ι) (A : Data K) (r s : Corner) {n : ℕ} (w : Witness n) :
    answer A (cell K i r s w) = HiddenPanel.panel (A n).bit (A n).key r s w := by
  rw [cell,answer,((A n).valid i).2]
  by_cases h : s=HiddenPanel.route (A n).bit r
  · by_cases e : w=(A n).key <;> simp [HiddenPanel.panel,h,e]
  · simp [HiddenPanel.panel,h]

def raw (K : ι → Type) [∀ i, Field (K i)] (i : ι) : Port K
  | true::a::b::c::d::e::f::w => cell K i (a,b,c) (d,e,f) w.get
  | _ => .constant false

theorem raw_eq (i : ι) (A : Data K) : read (raw K i) A = Guarded.base i (panels A) := by
  funext z
  unfold read Guarded.base Wiring.read raw
  split
  · rw [cell_eq,Wiring.joined,OracleDiagonal.Tree.run_bit]
    rfl
  · rename_i miss
    unfold Wiring.joined
    split
    · rfl
    · exact (miss _ _ _ _ _ _ _ rfl).elim
    · rfl

def panelQuery (q : Guarded.Request K) : Request K :=
  .probe q.n q.i ((q.atPoint ∘ some) ∘ Sum.inr)
    (fun b _ => q.atPoint none * eval ((q.atPoint ∘ some) ∘ Sum.inl) (HiddenPanel.routePoly b))
    q.readout

theorem panel_eval (q : Guarded.Request K) (A : Data K) :
    answer A (panelQuery q) = Guarded.answer (panels A) q := by
  rw [panelQuery,answer,Guarded.answer,Guarded.evaluate]
  simp only [panels,HiddenPanel.lift_eval,mul_assoc]

def rich (i : ι) (U : BooleanOracle) (enc : Guarded.Format K) (extra : Port K) : Port K
  | true::w => raw K i (true::w)
  | false::false::w => .constant (U w)
  | false::true::false::w => match enc w with
    | none => .constant false
    | some q => panelQuery q
  | false::true::true::w => extra w
  | _ => .constant false

theorem wiring (i : ι) (U : BooleanOracle) (enc : Guarded.Format K) (extra : Port K)
    (A : Data K) :
    (∀ w, read (rich i U enc extra) A (true::w) = Guarded.base i (panels A) (true::w)) ∧
    (∀ w, read (rich i U enc extra) A (false::false::w) = U w) ∧
    (∀ w q, enc w = some q → read (rich i U enc extra) A (false::true::false::w) =
      Guarded.answer (panels A) q) ∧
    (∀ w, read (rich i U enc extra) A (false::true::true::w) = read extra A w) := by
  refine ⟨fun w => congrFun (raw_eq i A) _,fun _ => rfl,fun w q h => ?_,fun _ => rfl⟩
  unfold read
  rw [rich,h]
  exact panel_eval _ A

def plus (D : Port K) (H : Language) : Port K
  | true::z => D (true::z)
  | false::false::z => D (false::z)
  | false::true::z => .constant (decide (z ∈ H))
  | _ => .constant false

theorem plus_eq (D : Port K) (A : Data K) (H : Language) :
    ExtraOracle.plus (read D A) H = read (plus D H) A := by
  funext z
  cases z with
  | nil => rfl
  | cons b z =>
    cases b with
    | true => rfl
    | false =>
      cases z with
      | nil => rfl
      | cons b z => cases b <;> rfl

theorem common [∀ i, Fintype (K i)] (i : ι) (U : BooleanOracle) (enc : Guarded.Format K)
    (extra : Port K) :
    ∃ A : Data K,
      let B := Guarded.base i (panels A)
      let L := goal A
      let R := read (rich i U enc extra) A
      AccessGap.represents B L ∧ Relative.both B L ∧ ¬Relative.fast B L ∧ L ∉ PH ∧
        ¬Relative.fast R L ∧ ∀ H ∈ PH, ¬Relative.fast (ExtraOracle.plus R H) L := by
  obtain ⟨H,list⟩ := HierarchyList.list_ph
  let R := rich i U enc extra
  let D : ℕ → Port K
    | 0 => raw K i
    | 1 => R
    | n+2 => if (Nat.unpair n).1=0 then
        fun w => .constant (decide (w.tail ∈ H (Nat.unpair n).2))
      else plus R (H (Nat.unpair n).2)
  obtain ⟨A,no⟩ := separation D
  refine ⟨A,AccessGap.exact i (Guarded.blank K) (panels A),
    Relative.witnesses i (Guarded.blank K) (panels A),?_,?_,no 1,?_⟩
  · rw [← raw_eq]
    exact no 0
  · intro mem
    obtain ⟨j,e⟩ := list _ mem
    have fail := no (Nat.pair 0 j+2)
    simp only [D,Nat.unpair_pair,ite_true] at fail
    apply fail
    apply AccessGap.side_fast
    intro x
    rw [← e]
    change decide (x ∈ H j) = true ↔ x ∈ H j
    exact decide_eq_true_iff
  · intro T mem
    obtain ⟨j,e⟩ := list _ mem
    have fail := no (Nat.pair 1 j+2)
    simp only [D,Nat.unpair_pair,one_ne_zero,ite_false] at fail
    rw [plus_eq,← e]
    exact fail

end
end BarrierRoundTrip.Joint
#print axioms BarrierRoundTrip.Joint.raw_eq
#print axioms BarrierRoundTrip.Joint.wiring
#print axioms BarrierRoundTrip.Joint.common

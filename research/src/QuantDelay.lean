import QuantEarlyProof

/-! If a single terminal side costs a cubic fraction, attach an
independent prefix guard to any competing inductive circuit.
A failure remains possible only *after* the protected early steps.
The competitor itself can have any internal DAG arrangement. -/
namespace CoastlineQ.Quant.Delay
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width)
open scoped Classical
noncomputable section
variable {P : Packet} {C E : RawCircuit} {H n : ℕ}
  {k : QuantOrigin.Key P.D.toTM} {s : Bool}

def factor (D : TMDesc) := 32*Side.multiplier D
def cost (D : TMDesc) := factor D*(1600^2)
def purse (D : TMDesc) (n : ℕ) := Nat.sqrt (n^3/factor D)
def horizon (D : TMDesc) (n : ℕ) := Nat.sqrt (n/cost D)-1

theorem pos (D : TMDesc) : 0<factor D ∧ 0<cost D := by
  unfold cost factor Side.multiplier Side.factor Raw.factor
  constructor <;> positivity

theorem room (D : TMDesc) (n) (l : cost D≤n) :
    cost D * (horizon D n+1)^2 ≤ n := by
  have p := (pos D).2
  have e : 1≤Nat.sqrt (n/cost D) := by
    apply Nat.le_sqrt.mpr
    exact (Nat.le_div_iff_mul_le p).mpr (by simpa)
  rw [horizon,Nat.sub_add_cancel e,Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le p).mp (Nat.sqrt_le' _)

theorem large (D : TMDesc) (n t : ℕ) (l : cost D*(t+1)^2≤n) :
    t≤horizon D n := by
  have x : t+1≤Nat.sqrt (n/cost D) :=
    Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (pos D).2).mpr (by rw [Nat.mul_comm];exact l))
  unfold horizon;omega

theorem allowed (D : TMDesc) (l : cost D*(H+1)^2≤n) :
    1600*n*(H+1) ≤ purse D n := by
  rw [purse,Nat.le_sqrt',Nat.le_div_iff_mul_le (pos D).1]
  calc
    _ = n^2*(cost D*(H+1)^2) := by unfold cost;ring
    _ ≤ n^2*n := Nat.mul_le_mul_left _ l
    _ = n^3 := by ring

theorem interval (clk : P.w=2*n+3) (big : 4≤n) (l : cost P.D*(H+1)^2≤n) :
    width P.w+3≤purse P.D n ∧
    512*(min H P.d+1)*(P.w+1)≤purse P.D n := by
  have max := allowed _ l
  constructor
  · have a : 1600*n≤1600*n*(H+1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold width;omega
  · apply le_trans _ max
    calc
      _ ≤ 512*(H+1)*(3*n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ (min_le_left _ _))) (by omega)
      _ = 1536*n*(H+1) := by ring
      _ ≤ 1600*n*(H+1) := Nat.mul_le_mul_right _ (by omega)

theorem threshold {g W : ℕ} (base : W+3≤purse P.D n)
    (lim : g≤purse P.D n+purse P.D n+1) :
    Side.multiplier P.D*Table.price W g≤n^3 := by
  let b := purse P.D n
  have small : Table.price W g≤32*b^2 := by
    have high : W+g+2≤4*b := by unfold b;omega
    calc
      _ ≤ 2*(W+g+2)^2 := by unfold Table.price;nlinarith
      _ ≤ 2*(4*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
      _ = 32*b^2 := by ring
  apply (Nat.mul_le_mul_left _ small).trans
  rw [show Side.multiplier P.D*(32*b^2)=b^2*factor P.D by unfold factor;ring]
  exact (Nat.le_div_iff_mul_le (pos _).1).mp (Nat.sqrt_le' _)

/-- One priced conjunction shields the entire prefix. No per-exit
budget is charged for each early clock tick. -/
theorem attach (front : Early.stable P H E) (small : E.length≤purse P.D n)
    (base : width P.w+3≤purse P.D n)
    (wf : C.WellFormed (width P.w)) (ind : Stop.inductiveOn P id (Raw.labels (width P.w) C))
    (price : 2*factor P.D*C.encode.length≤n^3) :
    ∃ G, G.WellFormed (width P.w) ∧ Stop.inductiveOn P id (Raw.labels (width P.w) G) ∧
      Side.multiplier P.D*G.encode.length≤n^3 ∧
      Raw.labels (width P.w) G=Raw.labels (width P.w) E ∩ Raw.labels (width P.w) C := by
  obtain ⟨D,v,low,eq⟩ := Prune.shrink wf
  have costD : D.length≤purse P.D n := by
    apply Nat.le_sqrt.mpr
    apply low.trans
    apply (Nat.le_div_iff_mul_le (pos _).1).mpr
    rwa [show 2*C.encode.length*factor P.D=2*factor P.D*C.encode.length by ring]
  obtain ⟨G,u,k,act⟩ := Raw.conjunction front.1 v
  have common : Raw.labels (width P.w) G=Raw.labels (width P.w) E ∩ Raw.labels (width P.w) C := by
    ext x
    rw [Finset.mem_inter,Raw.mem,Raw.mem,Raw.mem]
    by_cases l : x.length=width P.w
    · have same : Binary.observe D x=Binary.observe C x := by rw [Binary.observe,eq x l];rfl
      rw [act x l,same,Bool.and_eq_true];tauto
    · exact iff_of_false (fun h => l h.1) (fun t => l t.1.1)
  have charged : G.encode.length≤Table.price (width P.w) G.length :=
    RawCircuit.encode_length_le _ _ _ rfl u.2
  refine ⟨G,u,?_,(Nat.mul_le_mul_left _ charged).trans
    (threshold (P:=P) base (by omega)),common⟩
  rw [common]
  intro r l
  by_contra no
  obtain ⟨x,z,t⟩ := Stop.grows P id _ l _ no
  exact z (Finset.mem_inter.mpr ⟨t _ Finset.inter_subset_left (front.2.1 r l),
      t _ Finset.inter_subset_right (ind r l)⟩)

/-- The canonical failed row still defeats the original competing
circuit, with its original untouched inputs and maximal free time. -/
theorem delay (codec : Stop.Codec P) (high : Side.expensive P n k s)
    (front : Early.stable P (min H P.d) E) (small : E.length≤purse P.D n)
    (base : width P.w+3≤purse P.D n)
    (wf : C.WellFormed (width P.w)) (ind : Stop.inductiveOn P id (Raw.labels (width P.w) C))
    (price : 2*factor P.D*C.encode.length≤n^3) :
    ∃ z y j m, H≤j ∧ Canonical.frame P k s C z j m ∧
      Canonical.acceptsOld P k s j m C ∧ Canonical.incompatible P k s j m z y ∧
      ¬(Canonical.tests P C z ∧ Canonical.tests P C y) := by
  obtain ⟨G,w,i,l,e⟩ := attach front small base wf ind price
  obtain ⟨r,g⟩ := Side.exposed high l w i
  obtain ⟨z,j,m,_,f⟩ := Canonical.normalize codec g
  obtain ⟨v,d,ok,stop,key,mode,tickets,one⟩ := f
  have meet := Tickets.enough tickets
  rw [e] at meet
  have pre := monotone P id Finset.inter_subset_left _ _ _ _ meet
  have rest := monotone P id Finset.inter_subset_right _ _ _ _ meet
  have late : H≤j := by
    by_contra! early
    have no := front.2.2 j m (Tickets.target m.workHead) (Canonical.payload k s)
      ⟨⟨_,v,d⟩,ok,stop⟩ (lt_min early ok.1) pre
    have yes : Native.dangerB (Tickets.target m.workHead)
        (Staged.contents P m (Tickets.target m.workHead) (Canonical.payload k s))=true :=
      (Native.dangerB_correct _ _).mpr ⟨(0:Fin 2),rfl,one⟩
    exact Bool.false_ne_true (no.symm.trans yes)
  have actual : Canonical.frame P k s C z j m :=
    ⟨v,d,ok,stop,key,mode,(Tickets.canonical _ _ _).mp rest,one⟩
  obtain ⟨y,h⟩ := Canonical.partner codec actual
  exact ⟨z,y,j,m,late,actual,Canonical.paid_old actual,h,h.2 C (Canonical.paid_old actual)⟩

end
end CoastlineQ.Quant.Delay
#print axioms CoastlineQ.Quant.Delay.interval
#print axioms CoastlineQ.Quant.Delay.attach
#print axioms CoastlineQ.Quant.Delay.delay

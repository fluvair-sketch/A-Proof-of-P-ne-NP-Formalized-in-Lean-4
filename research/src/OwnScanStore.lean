import OwnScanPrint

/-! Guarded address tests on a sparse calendar of actual writes.
A large address cannot alias a smaller one under truncation. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Bus (Reading Calc Has)
open Quant.Early (Span Calendar)
open scoped Classical
noncomputable section

variable {D : TMDesc} {w b p T R : ℕ} {C : RawCircuit}

def address (b R : ℕ) (a : Writable) (i : Fin 2) (x : Reading D w) :=
  index (x.a i)≤R ∧ Bus.isOut (x.a i)=Bus.isOut a ∧ short b (index (x.a i))=index a

def row (b R : ℕ) (e : Span) (x : Reading D w) :=
  inside b e.lo e.hi x → ∀ i, address b R e.cell i x → x.v i=e.letter

theorem target (g : Common D w p R C) (l : b≤w) (a : Writable) (i : Fin 2) :
    Calc (Bus.panel D w) C (8*(b+1)+3) (address b R a i) := by
  have tag := Bus.choose (Bus.side (D:=D) i g.top) (Bus.isOut a)
  have short := Bus.low_eq (Bus.number (D:=D) i g.top) l (index a)
  apply ((g.small i).calc.and (tag.and short)).adjust (by omega)
  intro x
  simp [address,Bus.addrNo,Motion.short]

theorem one (g : Common D w p R C) (l : b≤w) (e : Span) :
    Calc (Bus.panel D w) C (46*(b+1)) (row b R e) := by
  have each (i) := (target g l e.cell i).imp (Bus.letter (D:=D) i g.top e.letter)
  apply ((span g l e.lo e.hi).imp ((each 0).and (each 1))).adjust (by omega)
  intro x
  constructor
  · intro h t i
    fin_cases i
    · exact (h t).1
    exact (h t).2
  exact fun h t => ⟨h t 0,h t 1⟩

theorem addr_ok (low : R<2^b) (a : Writable) (mem : a∈watch R)
    (x : Reading D w) (i : Fin 2) :
    address b R a i x ↔ x.a i=a := by
  constructor
  · rintro ⟨l,e,h⟩
    rw [short,Nat.mod_eq_of_lt (l.trans_lt low)] at h
    generalize x.a i=y at e h ⊢
    cases y <;> cases a <;> simp [Bus.isOut,index] at e h ⊢ <;> exact h
  intro h
  rw [address,h]
  have l := (member _).mp mem
  exact ⟨l,rfl,Nat.mod_eq_of_lt (l.trans_lt low)⟩

theorem read_store {f : ℕ → Writable → Γ} {S : List Span}
    (cal : Calendar T (watch R) f S) (low : R<2^b) (small : T<2^b)
    (x : Reading D w) (t : x.t≤T) :
    (∀ e∈S, row b R e x) ↔ ∀ i, x.a i∈watch R → x.v i=f x.t (x.a i) := by
  have stamp : shortTime b x=x.t := Nat.mod_eq_of_lt (t.trans_lt small)
  constructor
  · intro h i a
    obtain ⟨e,l,y,left,right⟩ := cal.cover x.t t _ a
    have v := h e l (by rw [inside,stamp];exact ⟨left,right⟩) i
      ((addr_ok low _ (cal.sound _ l).2.2.1 x i).mpr y.symm)
    have g := (cal.sound _ l).2.2.2 _ left right
    rw [y] at g
    exact v.trans g.symm
  intro h e l time i u
  obtain ⟨_,_,a,g⟩ := cal.sound _ l
  have k := (addr_ok low _ a x i).mp u
  rw [inside,stamp] at time
  have v := h i (by rw [k];exact a)
  rw [k] at v
  exact v.trans (g _ time.1 time.2)

def fee (D : TMDesc) (u p : ℕ) := startup D p+unit D u p+144
def cost (D : TMDesc) (u p w b R K : ℕ) :=
  fee D u p * ((w+1)+(b+1)*(R+K+1))

theorem price {K e s a : ℕ} {u : ℕ} (h : s≤2*(R+1)+2*K) (d : e=K+1)
    (l : a≤startup D p*(w+1)+(40*(w+1)+unit D u p*(b+1)*e+
        ((46*(b+1)+1)*s+1)+1)+1) : a≤cost D u p w b R K := by
  have i : (46*(b+1)+1)*s ≤ (47*(b+1))*(2*(R+1)+2*K) := Nat.mul_le_mul (by omega) h
  have j : unit D u p*(b+1)*e≤unit D u p*(b+1)*(R+K+1) :=
    Nat.mul_le_mul_left _ (by omega)
  apply l.trans
  unfold cost fee
  have k := Nat.add_le_add i j
  ring_nf at k ⊢
  omega

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.read_store
#print axioms CoastlineQ.Own.Motion.price

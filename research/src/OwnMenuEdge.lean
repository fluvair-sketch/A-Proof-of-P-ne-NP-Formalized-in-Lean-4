import OwnMenuLayer

/-! Use one and the same encoded KEEP for the intersection of every
affordable invariant, its deeper layers, and each individual circuit.
The change is physical in the transition table but is not reachable. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Backward AllBack
open scoped Classical
noncomputable section

variable {P : Packet} {S : Set Bits} {t h : ℕ} {a : Addr} {e : Lineage.Row P}

theorem successor (k : Lineage.Kept P S t h a e) (clock : P.d<2^P.w) :
    (e.post a).key (t+1) a∈layer P S (h+1) := by
  have pass := Forced.step e.word t e.ctrl a e.old k.positive k.dec k.active k.support
  have tick : Stop.clip P.w (t+1)=t+1 :=
    Nat.fromBits_toBits (Nat.lt_of_le_of_lt k.active.1 clock)
  have eq := Stop.sameQuery P.D P.w (t+1) (Staged.after P e.ctrl e.old) a
    (Staged.contents P e.ctrl a e.old)
  rw [tick] at eq
  change query P.D P.w (t+1) (Stop.project P.w (Staged.after P e.ctrl e.old)) a
    (Staged.contents P e.ctrl a e.old)∈layer P S (h+1)
  rw [eq]
  exact pass

variable {j : ℕ} (A : TM j) (q : (machine A).toTM.Q) (x : Qualified A)
  {τ s B b : ℕ}

def old (dir : Bool) :=
  Row.old Γ.zero (Γ.ofBool (((family A).packet x)[0]?.getD false)) dir

structure Write (s : ℕ) (r : Lineage.Row (packet A x)) : Prop where
  state : r.ctrl=metaAt A q
  letters : r.old = old A x false
  before : r.pre.values 0=Γ.zero
  changes : r.put (.work (verdictAddr j))=some Γ.one
  after : (r.post (addr j false)).values 0=Γ.one
  witness : ∀ (S : Set Bits) (H : ℕ),
    (∀ dir, nodeKey A q x s dir ∈ layer (packet A x) S H) →
      Lineage.Kept (packet A x) S s H (addr j false) r

theorem write (held : Entry A q x τ s B) (wide : Time.ready j A≤length A x) :
    ∃ r : Lineage.Row (packet A x), Write A q x s r := by
  let o := Γ.ofBool (((family A).packet x)[0]?.getD false)
  let i := (packet A x).cfg.input.cells (Park.origin A)
  have go := live A held.signed
  have z := δ_one A held.signed i o
  have bound := fit A q x wide held.time false
  obtain ⟨r,state,prior,k⟩ := Row.make (packet A x) s (metaAt A q) Γ.zero o false
    (Own.legal A x).1 bound held.time go z.2
  have changed : r.put (.work (verdictAddr j))=some Γ.one := by
    rw [Lineage.Row.put,state,prior]
    have nz : (metaAt A q).workHead≠0 ∧ verdictAddr j=(metaAt A q).workHead :=
      ⟨by change 3*j+2≠0;omega,rfl⟩
    rw [ite_eq_left nz]
    change some (((machine A).toTM.δ q i (fun _ => Γ.zero) o).2.1 0).toΓ=some Γ.one
    rw [z.1]
    rfl
  refine ⟨r,state,prior,?_,changed,?_,k⟩
  · rw [Lineage.Row.pre,prior]
    rfl
  rw [Lineage.Row.update,show addr j false 0=Writable.work (verdictAddr j) from rfl,changed]
  rfl

variable {A q x} {r : Lineage.Row (packet A x)}

theorem Write.fiber (g : Write A q x s r) (entry : Entry A q x τ s B)
    (C : RawCircuit) (ok : candidate (packet A x) C)
    (price : Contest.penalty (length A x) C.encode.length≤B) :
    Lineage.Kept (packet A x) (allowed C) s 0 (addr j false) r ∧
      (r.post (addr j false)).key (s+1) (addr j false)∈allowed C := by
  have step := g.witness (allowed C) 0 (accepted A q entry C ok price)
  obtain ⟨_,_,space⟩ := (Own.legal A x).2.space
  have width : (packet A x).d<2^(packet A x).w := lt_of_le_of_lt (Nat.le_add_left ..) space
  have base : closed (packet A x) (view (packet A x) (allowed C)) := by
    rw [encoded];exact ok.2
  exact ⟨step,AllBack.descend base 1 (successor step width)⟩

theorem Write.layers (g : Write A q x s r) (sup : support A q x s h b) :
    Lineage.Kept (packet A x) (jointly (packet A x) b) s h (addr j false) r ∧
    (r.post (addr j false)).key (s+1) (addr j false)∈layer (packet A x) (jointly (packet A x) b) (h+1) := by
  have step := g.witness _ h sup
  obtain ⟨_,_,space⟩ := (Own.legal A x).2.space
  exact ⟨step,successor step (lt_of_le_of_lt (Nat.le_add_left ..) space)⟩

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.write
#print axioms CoastlineQ.Own.Menu.Write.fiber
#print axioms CoastlineQ.Own.Menu.Write.layers

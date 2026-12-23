import OriginTrace
import OriginBands

/-! A spurious supported consequence has a spurious old pair in the very same decoded KEEP row. Follow those choices down. This constructs one path of false facts, not a fictitious machine execution. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

abbrev Port := Fin 2 → Fin 2 ⊕ Bool
def oldAddr {Q : Type} (m : Meta Q) (a : Addr) (f : Port) : Addr :=
  fun i => extendAddr m a (f i)
def back (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) (f : Port) :=
  query P.D P.w t m (oldAddr m a f) (fun i => v (f i))
def out (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) :=
  query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v)
def real (P : Packet) (z : Bits) :=
  ∃ (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (w : Ink),
    NativeFits P.w t m a ∧ t≤P.d ∧ m.state≠P.D.toTM.qhalt ∧ Function.Injective a ∧
    z=query P.D P.w t m a w ∧ ActualTraceInv P.D.toTM P.cfg t m a w
def link (P : Packet) (A : Set Bits) (z y : Bits) :=
  ∃ (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) (f : Port),
    r∈Stop.positive P ∧
    decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧
    Staged.active P t m a v ∧ prior (view P A) t m a v=true ∧
    distinctB (oldAddr m a f)=true ∧ z = out P t m a v ∧ y=back P t m a v f
variable {y : Bits}
theorem one_earlier (d : bounded P) (h : link P A z y) :
    degree P y+1=degree P z := by
  obtain ⟨r,t,m,a,v,f,_,_,g,_,_,rfl,rfl⟩ := h
  have l := g.1
  unfold bounded at d
  rw [out,back,time P (by omega : t<2^P.w),time P (by omega : t+1<2^P.w)]

theorem predecessor (h : z∈H P A) (v : z∉minimum P) :
    ∃ y, y∈A ∧ y∉minimum P ∧ link P A z y := by
  change Forced P A z at h
  cases h with
  | seed r a u d f => exact (v (min_closed P (Forced.seed r a u d f))).elim
  | step r t m a b u d l p =>
    by_contra! none
    apply v
    apply min_closed
    refine Forced.step r t m a b u d l (change_prior p ?_)
    intro f s y e
    exact Classical.byContradiction fun w =>
      none y e w ⟨r,t,m,a,b,f,u,d,l,p,s,rfl,rfl⟩

theorem genuine (c : Stop.Codec P) (g : Negative P.D P.w P.d P.cfg)
    (p : real P z) : z∈minimum P := by
  obtain ⟨_,_,_,_,f,l,r,i,rfl,v⟩ := p
  exact forced c g f l r i v

theorem fitted (h : link P A z y) :
    ∃ (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (w : Ink),
      NativeFits P.w t m a ∧ t<P.d ∧ m.state≠P.D.toTM.qhalt ∧ Function.Injective a ∧
      y=query P.D P.w t m a w := by
  obtain ⟨r,t,m,a,b,f,u,d,l,p,s,rfl,rfl⟩ := h
  obtain ⟨j,k⟩ := Early.oldFits (P:=P) d
  refine ⟨t,m,oldAddr m a f,fun i => b (f i),⟨j.1,j.2.1,j.2.2.1,j.2.2.2.1,?_⟩,
    l.1,l.2.1,(distinctB_correct _).mp s,rfl⟩
  intro i
  rw [oldAddr]
  cases f i with
  | inl w => exact j.2.2.2.2 w
  | inr w => cases w
             · exact k.2.2.2.2 0
             · exact k.2.2.2.2 1

def Path (P : Packet) (A : Set Bits) (z : Bits) (h : ℕ) (f : ℕ → Bits) :=
  f 0=z ∧
  (∀ i≤h, f i∈layer P A (h-i) ∧ f i∉minimum P ∧ degree P (f i)+i=degree P z) ∧
  ∀ i<h, link P (layer P A (h-(i+1))) (f i) (f (i+1))
theorem trajectory (d : bounded P) (l : z∈layer P A h) (u : z∉minimum P) :
    ∃ f, Path P A z h f := by
  induction h generalizing z with
  | zero =>
    refine ⟨fun _ => z,rfl,?_,fun i h => by omega⟩
    intro i p
    obtain rfl := Nat.eq_zero_of_le_zero p
    exact ⟨l,u,rfl⟩
  | succ h ih =>
    obtain ⟨y,g,k,e⟩ := predecessor (A:=layer P A h) l u
    obtain ⟨f,a,b,c⟩ := ih g k
    let w : ℕ → Bits := fun i => match i with | 0 => z | j+1 => f j
    refine ⟨w,rfl,?_,?_⟩
    · rintro (_|i) s
      · exact ⟨l,u,rfl⟩
      obtain ⟨m,n,p⟩ := b i (by omega)
      simp only [w,show h+1-(i+1)=h-i by omega]
      exact ⟨m,n,by have := one_earlier d e;omega⟩
    rintro (_|i) s
    · change link P (layer P A (h+1-1)) z (f 0)
      rw [a,Nat.add_sub_cancel];exact e
    change link P (layer P A (h+1-(i+1+1))) (f i) (f (i+1))
    rw [show h+1-(i+1+1)=h-(i+1) by omega]
    exact c i (by omega)

end
end CoastlineQ.Own.Origin

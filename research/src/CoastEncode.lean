import CoastDecoder
import Mathlib.Tactic.FinCases

/-! Exact separation of the physical input fields. Only inputs
inside the original representable bounds are inverted here. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}

abbrev Bits := List Bool
abbrev Addr := Fin 2 → Writable
abbrev Ink := Fin 2 → Γ
def width (w : ℕ) := 7*w+6
def query (raw : TMDesc) (w t : ℕ) (m : Meta raw.toTM.Q) (a : Addr) (v : Ink) : Bits :=
  keepTypedQuery w (typedInvHeader raw w t m) a v
def applyAt (raw : TMDesc) (w : ℕ) (R : Bits → Bool) : BoolInv 2 raw.toTM.Q :=
  fun t m a v => R (query raw w t m a v)

theorem head_size (m : Meta raw.toTM.Q) : (typedInvHeader raw w t m).length=5*w := by
  simp [typedInvHeader,Nat.length_toBits];omega
theorem address_size (a : Writable) : (keepAddressBits w a).length=w+1 := by
  cases a <;> simp [keepAddressBits,Nat.length_toBits]
theorem val_size (v : Γ) : (initialValueBits v).length=2 := by cases v <;> rfl
theorem format (m : Meta raw.toTM.Q) (a : Addr) (v : Ink) :
    query raw w t m a v=typedInvHeader raw w t m ++
       (keepAddressBits w (a 0) ++ keepAddressBits w (a 1)) ++
       (initialValueBits (v 0) ++ initialValueBits (v 1)) := by
  simp [query,keepTypedQuery,List.ofFn_succ]
theorem fixed (m : Meta raw.toTM.Q) (a : Addr) (v : Ink) :
    (query raw w t m a v).length=width w := by
  rw [format]
  simp only [List.length_append,head_size,address_size,val_size,width];omega

theorem two {a b c d : Bits} (e : a.length=b.length) (t : a++c=b++d) :
    a=b ∧ c=d := by
  have q := congrArg (List.take a.length) t
  rw [List.take_left,e,List.take_left] at q
  subst b
  exact ⟨rfl,List.append_cancel_left t⟩

theorem faithful (h : j<2^w) (l : t<2^w) (p : Nat.toBits w j=Nat.toBits w t) :
    j=t := by
  have e := congrArg Nat.fromBits p
  rwa [Nat.fromBits_toBits h,Nat.fromBits_toBits l] at e

theorem fields {m n : Meta raw.toTM.Q} {a b : Addr}
    (l : raw.w<w) (h : NativeFits w t m a) (k : NativeFits w j n b)
    (s : typedInvHeader raw w t m=typedInvHeader raw w j n) :
    t=j ∧ m=n := by
  unfold typedInvHeader at s
  obtain ⟨u,p⟩ := two (by simp [Nat.length_toBits]) s
  obtain ⟨v,q⟩ := two (by simp [Nat.length_toBits]) u
  obtain ⟨r,e⟩ := two (by simp [Nat.length_toBits]) v
  obtain ⟨f,g⟩ := two (by simp [Nat.length_toBits]) r
  have fit (x : raw.toTM.Q) : x.val<2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt) (Nat.pow_lt_pow_right (by decide) l)
  have hs : m.state=n.state := Fin.ext (faithful (fit _) (fit _) g)
  have i := faithful h.2.1 k.2.1 e
  have j := faithful h.2.2.1 k.2.2.1 q
  have o := faithful h.2.2.2.1 k.2.2.2.1 p
  exact ⟨faithful h.1 k.1 f,by cases m;cases n;dsimp only at hs i j o;congr⟩

theorem addresses {a b : Writable} (x : addressAtMost (2^w-1) a)
    (y : addressAtMost (2^w-1) b) (e : keepAddressBits w a=keepAddressBits w b) : a=b := by
  have p : 0<2^w := by exact Nat.two_pow_pos _
  cases a <;> cases b <;> simp only [addressAtMost,keepAddressBits,List.cons.injEq] at x y e
  all_goals
    obtain ⟨l,h⟩ := e
    first | contradiction | congr 1;exact faithful (w:=w) (by omega) (by omega) h

theorem symbols : Function.Injective initialValueBits := by
  intro a b e;cases a <;> cases b <;> first | rfl | contradiction

theorem injective {m n : Meta raw.toTM.Q} {a b : Addr} {u v : Ink}
    (l : raw.w<w) (h : NativeFits w t m a) (k : NativeFits w j n b)
    (e : query raw w t m a u=query raw w j n b v) : t=j ∧ m=n ∧ a=b ∧ u=v := by
  rw [format,format] at e
  obtain ⟨g,q⟩ := two (by simp only [List.length_append,head_size,address_size]) e
  obtain ⟨p,f⟩ := two (by rw [head_size,head_size]) g
  obtain ⟨d,r⟩ := fields (a:=a) (b:=b) l h k p
  obtain ⟨f0,f1⟩ := two (by rw [address_size,address_size]) f
  obtain ⟨q0,q1⟩ := two (by rw [val_size,val_size]) q
  refine ⟨d,r,?_,?_⟩
  · funext i
    have e (i) := addresses (h.2.2.2.2 i) (k.2.2.2.2 i)
    fin_cases i
    · exact e _ f0
    exact e _ f1
  funext i;fin_cases i
  · exact symbols q0
  exact symbols q1
end
end KnotRoundTrip.Next.Coast.Native

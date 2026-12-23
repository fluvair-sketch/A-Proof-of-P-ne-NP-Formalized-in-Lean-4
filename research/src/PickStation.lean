import ShoreLink

/-! A fully specified always-safe parked family. Only repeated
copies of a flat transition table are used to obtain more packet
space. The entire packet depends on n; it has no formula bits. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (width query invariantOfCode clears)
open Coast.Native (short N wires deadline checkpoint)
open Coast.Table (atBit)
open scoped Classical
noncomputable section
variable {D : TMDesc} {w t i j m n b k : ℕ} {x y z : Bits} {φ : CNF}

def symbols : List Γ := [.start,.zero,.one,.blank]
def idle : DescAct := ⟨0,.blank,.blank,.stay,.stay,.stay⟩
def line (g w o : Γ) : DescEntry := ⟨0,g,w,o,idle⟩
def table := symbols.flatMap fun g => symbols.flatMap fun w => symbols.map (line g w)
def desc (n : ℕ) : TMDesc := ⟨1,0,1,table++List.replicate n (line .blank .blank .blank)⟩
def page (n : ℕ) := short (desc n)
theorem listed (g : Γ) : g∈symbols := by cases g <;> simp [symbols]
theorem given (n : ℕ) (g w o : Γ) : line g w o∈(desc n).entries :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,listed _,
    List.mem_flatMap.mpr ⟨w,listed _,List.mem_map.mpr ⟨o,listed _,rfl⟩⟩⟩)
theorem fields (n : ℕ) (e : DescEntry) (l : e∈(desc n).entries) : e.q=0 ∧ e.act=idle := by
  rcases List.mem_append.mp l with p|p
  · obtain ⟨g,_,a⟩ := List.mem_flatMap.mp p
    obtain ⟨w,_,b⟩ := List.mem_flatMap.mp a
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp b
    exact ⟨rfl,rfl⟩
  rw [(List.mem_replicate.mp p).2];exact ⟨rfl,rfl⟩
theorem lookup (n : ℕ) (g w o : Γ) : (desc n).lookup 0 g w o=idle := by
  let f := fun e : DescEntry => e.q == 0 && e.si == g && e.sw == w && e.so == o
  have r : f (line g w o)=true := by simp [f,line]
  cases h : (desc n).entries.find? f with
  | none =>
    have k := List.find?_eq_none.mp h _ (given n g w o)
    simp [r] at k
  | some e =>
    rw [TMDesc.lookup,show (desc n).entries.find? f=some e from h]
    exact (fields _ _ (List.mem_of_find?_eq_some h)).2
theorem state (n : ℕ) (g a o : Γ) :
    ((desc n).toTM.δ (desc n).toTM.qstart g (fun _ => a) o).1=(desc n).toTM.qstart := by
  apply Fin.ext
  change min ((desc n).lookup 0 g a o).q' _=0
  rw [lookup];rfl
theorem actual (n : ℕ) : Starts (desc n) := by
  have e : (desc n).WF := by
    refine ⟨by change 0<2^1;decide,by change 1<2^1;decide,?_,?_⟩
    · intro x p;rw [(fields _ _ p).1];exact Nat.two_pow_pos _
    intro x p;rw [(fields _ _ p).2];exact Nat.two_pow_pos _
  refine ⟨e,fun r => ?_,?_,fun g _ a o => ?_⟩
  · have u := given n .zero .zero .zero
    rw [r] at u;contradiction
  · exact fun h => (by decide : (0:ℕ)≠1) (congrArg Fin.val h)
  have f : a=(fun _ => a 0) := funext fun j => congrArg a (Subsingleton.elim _ _)
  rw [f]
  exact ⟨state _ _ _ _,fun t => by
    change (if g=Γ.start then Dir3.right else ((desc n).lookup 0 g (a 0) o).di)=_
    rw [ite_eq_right t,lookup];rfl⟩

theorem covered (n : ℕ) : 128+n≤N (desc n) := by
  have g : (desc n).entries.length=64+n := by
    rw [desc];simp only [List.length_append,List.length_replicate]
    rfl
  have p (u : List Γw) : (u.flatMap Γw.encode).length=2*u.length := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [List.flatMap_cons,List.length_append,Γw.length_encode,ih,List.length_cons];omega
  have a (l : List DescEntry) :
      l.length≤(l.flatMap fun e => e.syms 1++[Γw.blank]).length := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_append,List.length_cons,
        List.length_singleton];omega
  have m := a (desc n).entries
  rw [g] at m
  rw [N,short,pair_length,encodeDesc,p,TMDesc.syms]
  simp only [List.length_append,show (desc n).w=1 from rfl]
  omega
end
end KnotRoundTrip.Next.Shore.Pick

import CacheContact
import WholeMarker

/-! One execution from equal observed histories to the final bit.
The acquisition writes what it reads; the symbol persists at the
same position, including across arbitrary intervening work. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)

variable {x y : W} {i : ℕ} {L : Language} {T : ℕ → ℕ}
structure Verified (M : TM k) (T : ℕ → ℕ) (x : W) (i : ℕ) (b : Bool) : Prop where
  hit : Acquisition M x i b
  finish : ∃ t c, i+2≤t ∧ t≤clock T x.length ∧
    (machine M).reachesIn t ((machine M).initCfg x) c ∧ (machine M).halted c ∧
    c.output.cells 1=Γ.ofBool b ∧ atBit M c i=Γ.ofBool b ∧ saved M x c

theorem verifies (p : M.DecidesInTime L T) {b : Bool}
    (r : x[i]?=some b) (e : b=true ↔ x∈L) : Verified M T x i b := by
  have g : i<x.length := by
    by_contra! l
    rw [List.getElem?_eq_none l] at r;contradiction
  have j := store M x g
  have h : x[i]=b := Option.some.inj (j.present.symm.trans r)
  have a : Acquisition M x i b := h ▸ j
  obtain ⟨c,t,l,s,f,v⟩ := real M p x
  have k := (machine M).reachesIn_le_halt (copied M x) s f
  have o : i+2≤t := by omega
  have z : decide (x∈L)=b := decide_eq_true_iff.trans e.symm |> Bool.eq_iff_iff.mpr
  exact ⟨a,t,c,o,l,s,f,by rw [v,z],a.kept _ o _ s,after M s k⟩

def ahead (M : TM k) (x y : W) (i : ℕ) :=
  ∀ t≤ i+1, ∀ c d, (machine M).reachesIn t ((machine M).initCfg x) c →
    (machine M).reachesIn t ((machine M).initCfg y) d →
    memory M c=memory M d ∧ (t < i+1 → c.input.read=d.input.read)

theorem live (h : Cut x y i) :
    ahead M x y i ∧
    memory M (loading M x i)=memory M (loading M y i) ∧
    memory M (loading M x (i+1))≠memory M (loading M y (i+1)) ∧
    ∀ t, i+2≤t → ∀ c d,
      (machine M).reachesIn t ((machine M).initCfg x) c →
      (machine M).reachesIn t ((machine M).initCfg y) d → atBit M c i≠atBit M d i := by
  obtain ⟨u,b,p,q,n⟩ := contact M h
  refine ⟨u,(u _ le_rfl _ _ p.reaches q.reaches).1,n,fun t l c d r s => ?_⟩
  rw [p.kept t l c r,q.kept t l d s]
  cases b <;> decide

theorem trial {b : Bool} (h : Cut x y i) (p : M.DecidesInTime L T)
    (l : x[i]?=some b) (r : y[i]?=some (!b))
    (a : b=true ↔ x∈L) (c : (!b)=true ↔ y∈L) :
    ahead M x y i ∧ Verified M T x i b ∧ Verified M T y i (!b) ∧
    memory M (loading M x i)=memory M (loading M y i) ∧
    memory M (loading M x (i+1))≠memory M (loading M y (i+1)) ∧
    ∀ t, i+2≤t → ∀ u v,
      (machine M).reachesIn t ((machine M).initCfg x) u →
      (machine M).reachesIn t ((machine M).initCfg y) v → atBit M u i≠atBit M v i :=
  ⟨(live M h).1,verifies M p l a,verifies M p r c,(live M h).2⟩

theorem raw_sensor (φ : SAT.CNF) :
    let x := Elevator.Screen.board false φ
    let y := Elevator.Screen.board true φ
    Cut x y 632 ∧ ahead M x y 632 ∧ Acquisition M x 632 false ∧ Acquisition M y 632 true := by
  have s := Elevator.Screen.size.1
  have d (b) : (Elevator.Screen.board b φ)[632]?=some b := by
    rw [Elevator.Screen.block,←s,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have e (b) : (Elevator.Screen.board b φ).take 632=Elevator.Screen.begin := by
    rw [Elevator.Screen.block,←s,List.take_left]
  have p (b) : 632<(Elevator.Screen.board b φ).length := by
    rw [Elevator.Screen.block,List.length_append,s,Elevator.Screen.sign,List.length_append,
      List.length_replicate];omega
  have h : Cut (Elevator.Screen.board false φ) (Elevator.Screen.board true φ) 632 :=
    ⟨Elevator.Screen.same_size _,(e _).trans (e _).symm,p _,by rw [d,d];decide⟩
  have k (b) : Acquisition M (Elevator.Screen.board b φ) 632 b := by
    have v := store M _ (p b)
    have q := Option.some.inj (v.present.symm.trans (d b))
    exact Eq.mp (congrArg (Acquisition M (Elevator.Screen.board b φ) 632) q) v
  exact ⟨h,(live M h).1,k _,k _⟩
end
end KnotRoundTrip.Next.Cache

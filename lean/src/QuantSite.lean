import QuantHeader
import QuantGeneral

/-! Eliminate the two guessed target addresses, guessed old values
and the entire old row variable from a single exit obligation. Only
a time and three head positions remain. The exact set of old pairs
is fixed by the lookup key and the side of the terminal output. -/
namespace CoastlineQ.Quant.Site
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Tickets
open Canonical (frame acceptsOld payload carriedBit)
open scoped Classical
noncomputable section

variable {P : Packet} {k : QuantOrigin.Key P.D.toTM} {s : Bool} {C : RawCircuit}
  {t : ℕ} {m : Meta P.D.toTM.Q}

/-- All conditions below refer to the raw machine, the clock or
the query format. None mentions the proposed circuit. -/
def possible (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool)
    (t : ℕ) (m : Meta P.D.toTM.Q) :=
  t<P.d ∧ t<2^P.w ∧ metaAtMost (2^P.w-1) m ∧
  k∈Stop.exits P.D.toTM ∧ m.state=k.1 ∧ P.cfg.input.cells m.inputHead=k.2.1 ∧
  decide (m.outHead=1)=s ∧ (s=true → Side.overwrite P.D.toTM k)

def avoid (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool) (C : RawCircuit) :=
  ∀ t m, possible P k s t m → ¬acceptsOld P k s t m C

theorem project {r : Bits} (h : frame P k s C r t m) : possible P k s t m := by
  have out := (Canonical.test h).1
  obtain ⟨l,d,ok,halt,key,mode,_⟩ := h
  obtain ⟨t',i,w,u,_⟩ := Early.oldFits (P:=P) d |>.1
  have exit := Stop.exit_key P (j:=t) (m:=m) (a:=target m.workHead) (v:=payload k s)
    ⟨⟨_,l,d⟩,ok,halt⟩
  rw [key] at exit
  exact ⟨ok.1,t',⟨by omega,by omega,by omega⟩,exit,congrArg Prod.fst key,
    congrArg (fun u => u.2.1) key,mode,fun now => (out now).2⟩

theorem lift (codec : Stop.Codec P) (h : possible P k s t m)
    (tickets : acceptsOld P k s t m C) : ∃ r, frame P k s C r t m := by
  obtain ⟨lt,within,i,exit,control,symbol,mode,act⟩ := h
  let a := target m.workHead
  let v := payload k s
  have two : 1<2^P.w := by
    have e := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) codec.fit
    have q := Nat.two_pow_pos P.D.w
    omega
  have bound : ∀ j, addressAtMost (2^P.w-1) (a j) := by
    intro j
    fin_cases j
    · change 1≤2^P.w-1;omega
    · exact i.2.1
  have len : NativeFits P.w t m a := by
    obtain ⟨x,y,z⟩ := i
    exact ⟨within,by omega,by omega,by omega,bound⟩
  obtain ⟨r,l,d⟩ := Stop.spell codec v len
  have eq : Staged.key P m v=k := by
    exact Prod.ext control (Prod.ext symbol (Prod.ext rfl rfl))
  have same : m.outHead=1 → carriedBit k s=k.2.2.2 := by
    intro hit
    have e := mode.symm.trans (decide_eq_true_iff.mpr hit)
    simp [carriedBit,e]
  obtain ⟨member,halt⟩ := Finset.mem_filter.mp exit
  have live : m.state≠P.D.toTM.qhalt := by
    rw [control]
    exact (Finset.mem_erase.mp (Finset.mem_product.mp member).1).1
  have stop : (Staged.after P m v).state=P.D.toTM.qhalt := by
    change (P.D.toTM.δ m.state (P.cfg.input.cells m.inputHead) (fun _ => k.2.2.1) k.2.2.2).1=_
    rw [control,symbol];exact halt
  have current : (Staged.contents P m a v) 0=Γ.one := by
    change nextCell P.D.toTM P.cfg.input.cells m k.2.2.1 k.2.2.2 (.out 1) (carriedBit k s)=Γ.one
    rw [nextCell]
    split
    · rename_i head
      have q := mode.symm.trans (decide_eq_true_iff.mpr head.2.symm)
      rw [control,symbol]
      exact act q
    · rename_i held
      have e : s=false := by
        rw [←mode]
        exact decide_eq_false (by omega)
      rw [carriedBit,e];rfl
  have read : invariantOfCode (k:=2) P.D P.w C=reader P id (Raw.labels (width P.w) C) := by
    funext t m a v
    exact (Raw.observe (C:=C) (fixed (raw:=P.D) (w:=P.w) (t:=t) m a v)).symm
  unfold acceptsOld at tickets
  rw [read] at tickets
  exact ⟨r,l,d,⟨lt,live,distinct _,aliasing same⟩,stop,eq,mode,tickets,current⟩

theorem iff_local (codec : Stop.Codec P) (wf : C.WellFormed (width P.w))
    (ind : Stop.inductiveOn P id (Raw.labels (width P.w) C)) :
    Side.localOK P k s C ↔ avoid P k s C := by
  rw [Canonical.avoidance codec wf ind]
  constructor
  · intro none t m allowed admitted
    obtain ⟨r,q⟩ := lift codec allowed admitted
    exact none ⟨r,t,m,q⟩
  · rintro avoid ⟨r,t,m,q⟩
    exact avoid _ _ (project q) (Canonical.paid_old q)

theorem veto (codec : Stop.Codec P) (h : possible P k s t m)
    (tickets : acceptsOld P k s t m C) :
    ∃ z y, frame P k s C z t m ∧ Canonical.incompatible P k s t m z y ∧
      ¬(Canonical.tests P C z ∧ Canonical.tests P C y) := by
  obtain ⟨z,u⟩ := lift codec h tickets
  obtain ⟨y,v⟩ := Canonical.partner codec u
  exact ⟨_,_,u,v,v.2 _ tickets⟩
end
end CoastlineQ.Quant.Site
#print axioms CoastlineQ.Quant.Site.iff_local
#print axioms CoastlineQ.Quant.Site.veto

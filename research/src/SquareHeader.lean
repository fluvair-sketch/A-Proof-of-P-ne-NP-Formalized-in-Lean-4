import FillingSpot

/-! A signed literal in a fixed-size header. Use Z at index 0, Y at
1 and X at 2. Interpret false as the warm version, true as the cold
version. The tail, projection and every external job are unchanged.
No call to a SAT algorithm or equality test is made when printing. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}

def header (d : Bool) : CNF :=
  [[Lit.negVar 0,Lit.pos 2,Lit.pos 1],
   [⟨d,0⟩,Lit.negVar 2,Lit.negVar 1],
   [Lit.pos 1,Lit.negVar 1,Lit.pos 1]]
def form (d : Bool) (z : W) := header d++Spot.rest z
def emit (d : Bool) (z : W) := (form d z).encode
def fiber (d : Bool) (z : W) (y : Space) := {p | p∈cube (form d z) ∧ proj z p=y}

def rule (d Z Y X : Bool) :=
  (X=false → Y=false → Z=false) ∧ (X=true → Y=true → Z=d)
theorem test (d : Bool) (a : TotalAssignment) : CNF.evalTotal a (header d)=true ↔
    rule d (a 0) (a 1) (a 2) := by
  simp only [header,CNF.evalTotal,Clause.evalTotal,rule,List.all_cons,List.all_nil,
    List.any_cons,List.any_nil,Lit.evalTotal,Lit.negVar,Lit.pos]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases d <;> decide
theorem logic (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (form d z)=true ↔
      rule d (a 0) (a 1) (a 2) ∧ CNF.evalTotal a (Spot.rest z)=true := by
  rw [form,Pinned.eval_append,Bool.and_eq_true,test]
theorem typed (d : Bool) (z : W) : (form d z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with l|l
  · simp only [header,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl <;> rfl
  exact Spot.typed z c (List.mem_append_right _ l)
theorem head_length (d : Bool) : (header d).encode.length=60 := by cases d <;> rfl
theorem same (d : Bool) (z : W) : (emit d z).length=(Spot.text z).length := by
  have p : Spot.reset.encode.length=60 := rfl
  simp only [emit,form,Spot.text,Spot.plain,CNF.encode_append,List.length_append,head_length,p]
theorem width_eq (d : Bool) (z : W) : width (form d z)=width (Spot.plain z) :=
  congrArg (·+1) (same d z)
theorem large (z : W) : 2<width (Spot.plain z) :=
  (Spot.large true z).trans_eq (congrArg (·+1) (Spot.unchanged true z))
theorem fast (d : Bool) : emit d∈FP := by
  have u := drop_mem_FP Spot.simple_fp (UnaryFn.const 60)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (header d).encode) u) ?_
  intro z
  have p : Spot.reset.encode.length=60 := rfl
  rw [emit,form,CNF.encode_append,Spot.text,Spot.plain,CNF.encode_append,←p,List.drop_left]

def rest (z : W) (a : TotalAssignment) :=
  (∀ i, width (Spot.plain z)≤ i → a i=false) ∧ CNF.evalTotal a (Spot.rest z)=true
theorem actual (d : Bool) (z : W) (a : TotalAssignment) :
    vertex (form d z) a ↔ rest z a ∧ rule d (a 0) (a 1) (a 2) := by
  rw [vertex,width_eq,logic,rest];tauto
theorem original (z : W) (a : TotalAssignment) :
    vertex (Spot.plain z) a ↔ rest z a ∧ a 0=false ∧ a 1=false := by
  rw [vertex,rest,Spot.plain,Pinned.eval_append,Bool.and_eq_true,Spot.front];tauto

def adjust (a : TotalAssignment) (Z Y : Bool) : TotalAssignment :=
  fun i => if i=0 then Z else if i=1 then Y else a i
theorem keep (h : 2≤ i) (Z Y : Bool) : adjust a Z Y i=a i := by
  simp [adjust,show i≠0 by omega,show i≠1 by omega]
theorem change (t : rest z a) (f : ∀ i, 2≤ i → a i=b i) : rest z b := by
  have e := large z
  exact ⟨fun i l => (f i (by omega)).symm.trans (t.1 i l),(Spot.Ordered.tail f z).mp t.2⟩
theorem put (h : rest z a) (Z Y : Bool) : rest z (adjust a Z Y) :=
  change h (fun _ e => (keep e _ _).symm)

theorem lower (h : rest z a) : rest z (Spot.mute a) := by
  have j : vertex (Spot.plain z) (adjust a false false) :=
    (original _ _).mpr ⟨put h _ _,rfl,rfl⟩
  have f := ((original _ _).mp (Spot.mute_ok j)).1
  refine change f (fun i l => ?_)
  by_cases e : i=2
  · subst i;rfl
  rw [Spot.mute,Spot.mute,Function.update_of_ne e,Function.update_of_ne e,keep l]

theorem activation (a : TotalAssignment) (h : rest z a) (v : a 2=true) :
    Spot.project z a=Chambers.zero ∧ Spot.on z := by
  let c := adjust a true false
  have t : vertex (Spot.form true z) c := by
    rw [Spot.same_tail,vertex]
    have p := put h true false
    have e : width (NameSwap.head true++Spot.rest z)=width (Spot.plain z) := by
      rw [←Spot.same_tail];exact congrArg (·+1) (Spot.unchanged true z)
    rw [e,Pinned.eval_append,Bool.and_eq_true,NameSwap.htest]
    exact ⟨p.1,⟨rfl,v.symm⟩,p.2⟩
  obtain ⟨u,r⟩ := Spot.lit t v
  have e : Spot.project z c=Spot.project z a := by
    have l := Spot.spacer z
    have k : TapeCuts.skip (Spot.cut z) c=TapeCuts.skip (Spot.cut z) a :=
      funext fun i => keep (by omega) _ _
    rw [Spot.project,Spot.project,k]
  exact ⟨e.symm.trans u,r⟩

theorem upper (v : Spot.on z) : ∃ a, rest z a ∧ a 2=true := by
  obtain ⟨a,p,q⟩ := (Spot.entire true z).mpr v
  refine ⟨a,⟨?_,?_⟩,q⟩
  · have e : width (Spot.form true z)=width (Spot.plain z) :=
      congrArg (·+1) (Spot.unchanged true z)
    exact fun i l => p.1 i (e.trans_le l)
  have f := p.2
  rw [Spot.same_tail,Pinned.eval_append,Bool.and_eq_true] at f;exact f.2
end
end KnotRoundTrip.Next.Square

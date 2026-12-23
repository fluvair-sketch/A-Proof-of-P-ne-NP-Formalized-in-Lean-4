import UTestMotion

/-! An arbitrary list order with no repeated tester gives a single
list of named crossings. One auxiliary strand per equation. -/
namespace KnotRoundTrip.Next.Universal.Tester
open KnotRoundTrip.Next.Universal.Small (Shade flux live move)
open Strand (Path run hit)
open scoped Classical
noncomputable section

variable {I J : Type} (r : Routes I J) (W : J → Word I)
def trace (L : List J) := L.flatMap (fun j => block r j (W j))
def new (x : Data I) (z : Data J) (L : List J) : Data J := fun j =>
  if j∈L then move (value (fun i => flux (x i)) (W j)) (z j) else z j

theorem scan (x : Data I) (z : Data J) (L : List J) (nd : L.Nodup)
    (h : ∀ j, live (z j)=false) :
    run (trace r W L) (glue x z)=glue x (new W x z L) := by
  induction L with
  | nil =>
    have e : new W x z []=z := by funext i;simp [new]
    rw [e];rfl
  | cons j L ih =>
    obtain ⟨free,tail⟩ := List.nodup_cons.mp nd
    have e : new W x z L j=z j := ite_eq_right free
    have hp : live (new W x z L j)=false := e ▸ h j
    rw [show trace r W (j::L)=block r j (W j)++trace r W L from rfl,
        Strand.cat,ih tail,evaluate _ _ _ _ hp,e]
    apply congrArg (glue x)
    funext i
    by_cases q : i=j <;> simp [save,new,q]

def includeData (w : Path I) : Path (I ⊕ J) := w.map (fun a => (.inl a.1,.inl a.2))

theorem dataOnly (x : Data I) (z : Data J) (w : Path I) :
    run (includeData w) (glue x z)=glue (run w x) z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show includeData (J:=J) (a::w)=(.inl a.1,.inl a.2)::includeData w from rfl,
      Strand.cons,Strand.cons,ih]
    funext i
    cases i <;> simp [hit,glue]

def all (data : Path I) (L : List J) := includeData data ++ trace r W L
def closed (data : Path I) (L : List J) (x : Data I) (z : Data J) :=
  run (all r W data L) (glue x z)=glue x z

theorem trace_eq (data : Path I) (L : List J) (nd : L.Nodup) (complete : ∀ j,j∈L)
    (x : Data I) (z : Data J) (h : ∀ j, live (z j)=false) :
    closed r W data L x z ↔ run data x=x ∧
      ∀ j, move (value (fun i => flux (x i)) (W j)) (z j)=z j := by
  rw [closed,all,Strand.cat,scan _ _ _ _ _ nd h,dataOnly]
  have e : new W x z L=fun j => move (value (fun i => flux (x i)) (W j)) (z j) := by
    funext j;exact ite_eq_left (complete j)
  rw [e]
  constructor
  · intro t;exact ⟨funext fun i => congrFun t (.inl i),fun j => congrFun t (.inr j)⟩
  rintro ⟨a,b⟩;rw [a,funext b]

end
end KnotRoundTrip.Next.Universal.Tester

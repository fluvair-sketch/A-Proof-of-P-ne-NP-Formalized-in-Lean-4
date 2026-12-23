import HAmplify

/-! Erasure is stronger than an equality after the passive-colour
filter. If any distinguished control is missing from the intervening
tests, the full raw colouring transformation agrees for both switch
positions, on every top tuple including active testers. -/
namespace KnotRoundTrip.Next.Universal.Hide
open Strand (Row Path run)
open Tester (trace includeData)
open KnotRoundTrip.Next.Universal.Small (Test)
open scoped Classical
noncomputable section
variable {I J : Type}

def transform (w : Path J) : Equiv.Perm (Row J) :=
  ⟨run w,run w.reverse,Strand.reverse w,fun x => by
    simpa using Strand.reverse w.reverse x⟩

theorem append (v w : Path J) : transform (v++w)=transform v*transform w :=
  Equiv.ext fun x => Strand.cat v w x
theorem undo (w : Path J) : transform w.reverse=(transform w)⁻¹ := by
  apply Equiv.ext
  intro x
  rfl

def mute (keep : I → Bool) (w : Word I) := w.filter fun e => keep e.1
def generator (r : Tester.Routes I J) (j : J) (keep : I → Bool) (i : I) :=
  if keep i then transform (Tester.single r j i true) else 1

theorem evaluate (r : Tester.Routes I J) (j : J) (keep : I → Bool) (w : Word I) :
    transform (Tester.block r j (mute keep w))=value (generator r j keep) w := by
  induction w with
  | nil => exact Equiv.ext fun _ => rfl
  | cons e w ih =>
    rcases e with ⟨i,b⟩
    have eq : Tester.single r j i false=(Tester.single r j i true).reverse := by
      simp [Tester.single,List.reverse_append]
    have start : value (generator r j keep) ((i,b)::w)=
        factor (generator r j keep) (i,b)*value (generator r j keep) w := rfl
    rw [start,←ih]
    by_cases h : keep i=true
    · have list : mute keep ((i,b)::w)=(i,b)::mute keep w := by simp [mute,h]
      rw [list,show Tester.block r j ((i,b)::mute keep w)=
        Tester.single r j i b++Tester.block r j (mute keep w) from rfl,append]
      cases b <;> simp [factor,generator,h,eq,undo]
    have list : mute keep ((i,b)::w)=mute keep w := by simp [mute,h]
    rw [list]
    cases b <;> simp [factor,generator,h]

variable (n : ℕ) (f : ℕ → I) (l h : I → Bool)
variable (r : Switch.Ways I) (L : List (Test I)) (d : Path (Name I)) (keep : Name I → Bool)
def between := trace r (fun j => mute keep (post n f l h j)) L

theorem neutral {k : ℕ} (lim : k<2^n) (kill : keep (.inr (f k))=false)
    (x : Row (Name I ⊕ Test I)) : run (between n f l h r L keep) x=x := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    let w := post n f l h j
    have e : transform (Tester.block r j (mute keep w))=1 :=
      (evaluate r j keep w).trans
        (removed n f l h _ lim (by simp [generator,kill]) j)
    rw [show between n f l h r (j::L) keep=
      Tester.block r j (mute keep w)++between n f l h r L keep from rfl,Strand.cat,ih]
    exact congrArg (fun z : Equiv.Perm (Row (Name I ⊕ Test I)) => z x) e

def closed (s : Bool) : Small.Seam I := fun x z =>
  let path := includeData d ++ includeData (Switch.twist s).reverse ++ between n f l h r L keep ++
    includeData (Switch.twist s) ++ trace r (pre n f) L
  run path (Tester.glue x z)=Tester.glue x z

theorem known (s : Bool) (all : ∀ i, keep i=true) :
    closed n f l h r L d keep s=closure r L d n f l h s := by
  have e : (fun j => mute keep (post n f l h j))=post n f l h := by
    funext j;simp [mute,all]
  unfold closed between
  rw [e];rfl

theorem deleted {k : ℕ} (lim : k<2^n) (kill : keep (.inr (f k))=false) (s : Bool) :
    closed n f l h r L d keep s=
      fun x z => run (includeData d ++ trace r (pre n f) L) (Tester.glue x z)=Tester.glue x z := by
  funext x z
  simp only [closed,Strand.cat,neutral n f l h r L keep lim kill]
  have q : includeData (J:=Test I) (Switch.twist s : Path (Name I)).reverse=
      (includeData (Switch.twist s : Path (Name I))).reverse := by
    simp [includeData]
  rw [q,Strand.reverse]

theorem invisible [Fintype I] {k : ℕ} (lim : k<2^n) (kill : keep (.inr (f k))=false) :
    Small.countAll (closed n f l h r L d keep false)=
    Small.countAll (closed n f l h r L d keep true) := by
  rw [deleted _ _ _ _ _ _ _ _ lim kill,deleted _ _ _ _ _ _ _ _ lim kill]

end
end KnotRoundTrip.Next.Universal.Hide

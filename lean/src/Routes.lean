import Book
import Windows

/-! # Actual paths, not just a formal contradiction on names

When the tape has a hit the two starts are joined by an odd path. When
it has none they are joined by an even path. The guard makes BOTH paths
long. Projecting two such paths from different tapes can give an odd
closed walk with just two changes of representative.
-/
namespace Routes
open Book Shutters Shutters.Node QuotientWalk Calibration
open LivePairs PNP
open scoped Classical
noncomputable section

abbrev Phys := Walk machine id

def atP (q : Query) (i : ℕ) (a u : Bool) (h : i ≤ width q) : Page :=
  ⟨q,port i a u,h⟩
def atG (q : Query) (i : ℕ) (a u : Bool) (h : i < width q) : Page :=
  ⟨q,gap i a u,h⟩

theorem actual {x y : Page} (b : Bool) (e : (Book.next b x).node = y.node) (src : x.q=y.q) :
    Phys x [b] y := by
  have eq : Book.next b x = y := by
    have same {a b : Page} (h : a.q=b.q) (g : a.node=b.node) : a=b := by
      cases a;cases b;simp only at h g;subst_vars;rfl
    exact same src e
  have step : Phys x [b] (Book.next b x) := link machine id x b
  rwa [eq] at step

/-- Travel on a chosen rail while every earlier slot is blank. -/
theorem rail (q : Query) (i : ℕ) (a u : Bool) (le : i ≤ width q)
    (empty : ∀ j < i, hit q j = false) :
    ∃ w, Phys (startAt q u) w (atP q i a u le) ∧ w.length = 2*i+1 := by
  induction i with
  | zero =>
    refine ⟨[!a],actual _ ?_ rfl,rfl⟩
    simp [Book.next,startAt,Shutters.flip,atP]
  | succ i ih =>
    obtain ⟨w,path,len⟩ := ih (by omega) (fun j lt => empty j (by omega))
    have e : Phys (atP q i a u (by omega)) [a] (atG q i a u le) := by
      refine actual a ?_ rfl
      simp [Book.next,Shutters.flip,atP,atG,show i ≠ width q by omega,empty i (by omega)]
    have f : Phys (atG q i a u le) [!a] (atP q (i+1) a u le) := by
      refine actual (!a) ?_ rfl
      cases a <;> simp [Book.next,Shutters.flip,atP,atG]
    exact ⟨_,join (join path e) f,by simp [len];omega⟩

theorem odd {q : Query} (yesQ : yes q) :
    ∃ w, Phys (startAt q false) w (startAt q true) ∧ w.length%2=1 ∧ 4*cap q < w.length := by
  have ex := (semantics q).mpr yesQ
  unfold live at ex
  let i := Nat.find ex
  have lt : i < width q := (Nat.find_spec ex).1
  have mark : hit q i = true := (Nat.find_spec ex).2
  have guard := ((hit_iff lt).mp mark).1
  have before (j) (l : j < i) : hit q j = false := by
    exact Bool.eq_false_iff.mpr (fun y => Nat.find_min ex l ⟨l.trans lt,y⟩)
  obtain ⟨u,A,lenA⟩ := rail q i false false lt.le before
  obtain ⟨v,B,lenB⟩ := rail q i false true lt.le before
  have e : Phys (atP q i false false lt.le) [false] (atP q i false true lt.le) := by
    refine actual false ?_ rfl
    simp [Book.next,atP,Shutters.flip,mark,lt.ne]
  exact ⟨_,join (join A e) (reverse B),by simp [lenA,lenB];omega,by simp [lenA,lenB];omega⟩

theorem even {q : Query} (noQ : ¬ yes q) :
    ∃ w, Phys (startAt q false) w (startAt q true) ∧ w.length%2=0 ∧ 4*cap q < w.length := by
  have none (i : ℕ) (le : i < width q) : hit q i = false := by
    exact Bool.eq_false_iff.mpr (fun y => noQ ((semantics q).mp ⟨_,le,y⟩))
  have half (b : Bool) : ∃ w, Phys (startAt q b) w ⟨q,stop false,trivial⟩ ∧ w.length=2*width q+2 := by
    obtain ⟨u,h,len⟩ := rail q (width q) b b le_rfl none
    have e : Phys (atP q (width q) b b le_rfl) [b] ⟨q,stop false,trivial⟩ := by
      refine actual b ?_ rfl
      cases b <;> simp [Book.next,atP,Shutters.flip]
    exact ⟨_,join h e,by simp [len]⟩
  obtain ⟨u,h,l⟩ := half false
  obtain ⟨v,k,t⟩ := half true
  refine ⟨_,join h (reverse k),?_,?_⟩
  · simp only [List.length_append,List.length_reverse,l,t];omega
  · simp only [List.length_append,List.length_reverse,l,t,width];omega

theorem project {X Y : Type} {M : Machine X} {x y : X} {w} (p : Walk M id x w y) (W : X → Y) :
    Walk M W (W x) w (W y) := by
  induction p with
  | stay => exact .stay _
  | step a b _ ih => exact .step a b ih
end
end Routes

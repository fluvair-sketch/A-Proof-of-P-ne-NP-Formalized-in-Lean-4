import RepeatVote
import RepeatSplit

/-! Decode an arbitrary approximate prediction by ordinary
majority. This uses no assignment, unknown error set or old
formula as an extra program input. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Repeat
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R V : Bits → Bits} {T W B : Bits → ℕ}

open Overall.Expand (family start)

def offset (r : ℕ) (x : Bits) := start (pad r x)+4+(pad r x).encode.length
def dataAt (r : ℕ) (x w : Bits) := skip 3 (Single.data (packet r x) (Assignment.get w))
def firstWord (r : ℕ) (x w : Bits) := skip 6 (dataAt r x w)

theorem correct (u : target (packet r x) false w) :
    CNF.evalTotal (firstWord r x w) (raw x)=true ∧
    ∀ j<span x, ∀ k<r, Assignment.get w (address r (offset r x) j k)=(!(firstWord r x w j)) := by
  have a := Edit.truth u
  obtain ⟨f,m,s,t,h,_,_,l⟩ := a
  obtain ⟨_,⟨_,_,p,q,v⟩,y⟩ := (reads _ _).mp f
  rw [(meaning r x).2.2.2.1] at y
  have d : dataAt r x w 2=true := v m (q s t)
  have e : dataAt r x w 3=true := p h l
  have g : valid (dataAt r x w) (start (pad r x)) (stream (span x) r ++ raw x) := y
  obtain ⟨k,z⟩ := repeat_ok g e d
  refine ⟨genuine k e d,fun j l i u => ?_⟩
  have j₀ := z j l i u
  unfold dataAt Single.data Overall.Expand.inside skip at j₀
  rw [(meaning r x).2.1] at j₀
  rw [address,offset,show start (pad r x)+4+(pad r x).encode.length+2*(j*r+i)=
    start (pad r x)+2*(j*r+i)+3+1+(pad r x).encode.length by omega]
  unfold firstWord dataAt Single.data Overall.Expand.inside skip
  rw [(meaning r x).2.1]
  exact j₀

theorem offset_fp (v : UnaryFn T) : UnaryFn (fun x => offset (T x) x) := by
  have a := pad_fp v
  have b : (fun x => (family (pad (T x) x)).encode)∈FP :=
    mem_FP_of_eq (mem_FP_comp a Overall.Expand.print_fp)
      (fun x => Overall.Expand.output (pad (T x) x))
  exact (((UnaryFn.const 6).max ((UnaryFn.length b).add (UnaryFn.const 1))).add
    (UnaryFn.const 4)).add (UnaryFn.length a)

def answer (r : ℕ) (x y : Bits) :=
  Assignment.ofFn (span x) (read r (offset r x) y)
theorem obtained (p : target (packet r x) false w) (h : near r y w) :
    ThreeSAT.Witness (ThreeSAT.reduction x) (answer r x y) := by
  obtain ⟨a,b⟩ := correct p
  have e : answer r x y=Assignment.ofFn (span x) (firstWord r x w) := by
    apply List.ext_getElem
    · simp [answer]
    intro i l k
    have g : i<span x := k.trans_eq (Assignment.ofFn_length _ _)
    have j := recovers h (b i g)
    simpa only [answer,Assignment.ofFn,List.getElem_map,List.getElem_range] using j
  rw [e,←raw_code,Inside.Channel.truth (simple x),Assignment.ofFn_length,
    ←CNF.evalTotal_get_internal]
  change span x≤span x ∧ _
  refine ⟨le_rfl,?_⟩
  rw [show span x=Chambers.width (raw x) from rfl,Filling.writes]
  exact (Chambers.full a).2

theorem answer_fp (v : UnaryFn T) (f : R∈FP) :
    (fun x => answer (T x) x (R (packet (T x) x)))∈FP :=
  decode_fp v (offset_fp v) (mem_FP_comp (packet_fp v) f) span_fp

end
end KnotRoundTrip.Next.Shore.Apex.Single.Repeat

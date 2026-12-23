import VBatch

/-! One preselected generator for every equal-length public word.
Only the input length controls the formula. The position word z
contains the original SAT query. The two literal children reproduce
its actual extension questions. -/
namespace KnotRoundTrip.Next.Batch
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests
open Ports (Bits)
open scoped Classical
noncomputable section

def unpack (t : Bits) :=
  pair (pairFst (pairFst t)) (pairSnd (pairFst t)++(pairSnd t).drop 1)
def task := unpack ⁻¹' PNP.PrefixLanguage.language
theorem unpack_fp : unpack∈FP :=
  mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (Cobham.appendFn_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
      (drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)))
theorem task_NP : task∈NP := mem_NP_preimage unpack_fp PNP.PrefixLanguage.mem_NP
theorem fix_once : ∃ g, Prints task g := printer task_NP

theorem token_task (q : Query) (b : Bool) :
    token (packed q) b∈task ↔ yes (child q b) := by
  simp only [task,Set.mem_preimage,token,unpack,packed,pairFst_pair,pairSnd_pair]
  exact mem_pairLang_pair PNP.PrefixLanguage.Live _ _

variable {g : Bits → Bits}

theorem carry (p : Prints task g) {q : Query} {b : Bool} (h : Forced q b) :
    Forced (query g (packed q)) b :=
  (forced p _ _).mpr fun i => (token_task q i).trans (h.2 i)

theorem formula_fp (p : Prints task g) : (fun z => (query g z).1)∈FP := by
  refine mem_FP_of_eq (mem_FP_comp (uniform p none) pairFst_mem_FP) (fun z => ?_)
  simp only [Function.comp_apply,packed,pairFst_pair];rfl

def k15 (g : Bits → Bits) (z : Bits) (a : Bool) :=
  Static.value (Static.base (g (key z))) (token z a)

theorem read_forced (p : Prints task g) {z : Bits} {b : Bool} (h : Forced (query g z) b)
    (a : Bool) : k15 g z a=1 ↔ a≠b :=
  (read_k15 p z a).trans (not_congr ((forced p _ _).mp h a))

/-- Every role, both real children and the parent on the same
preselected formula. The K15 statements concern the source root of
the very same compiler. They do not assume K15 itself is public data. -/
structure Opposite (g : Bits → Bits) (k : ℕ) (z t : Bits) : Prop where
  equal : z.length=t.length
  left : Forced (query g z) false
  right : Forced (query g t) true
  six : ∀ a b, Physical (role g z a) (role g t b)
  visible : ∀ a, exposed k (role g z a)=exposed k (role g t a)
  histories : Switch.collision (Switch.pairSet (query g z) (query g t))
  parity : ∀ i, (k15 g z i=1 ↔ i=true) ∧ (k15 g t i=1 ↔ i=false)

theorem make (p : Prints task g) {z t : Bits} {k : ℕ} (len : z.length=t.length)
    (l : Forced (query g z) false) (r : Forced (query g t) true)
    (eq : ∀ a, exposed k (role g z a)=exposed k (role g t a)) :
    Opposite g k z t := by
  refine ⟨len,l,r,fun a b => (all p len a b).1,eq,Switch.opposed l r,fun i => ?_⟩
  rw [read_forced p l,read_forced p r]
  cases i <;> decide

theorem modulus_all (p : Prints task g) (k : ℕ) :
    ∃ m, ∀ q r : Query, view m q=view m r →
      ∀ a, exposed k (role g (packed q) a)=exposed k (role g (packed r) a) := by
  obtain ⟨t,h⟩ := SameCenter.next_bit k
  choose level hi using fun a => query_modulus (fun q => role g (packed q) a)
    (uniform p a) (fun _ => rfl) (max t k)
  refine ⟨Finset.univ.sup level,fun q r eq a => ?_⟩
  have top := hi a q r (lower (Finset.le_sup (f:=level) (Finset.mem_univ _)) eq)
  exact Prod.ext (lower (le_max_right _ _) top)
    (funext (h _ _ (lower (le_max_left _ _) top)))

theorem target (p : Prints task g) :
    PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ z t, Opposite g k z t := by
  constructor
  · intro sep k
    obtain ⟨m,high⟩ := modulus_all p k
    obtain ⟨l,r,_,f,h,shape,eq⟩ := Ports.criterion.mp sep m
    let S := SixPorts.asScreen Ports.rack
    let u := S.stage l
    let v := S.stage r
    have len : (packed u).length=(packed v).length := (lengths shape).2.2.1
    exact ⟨packed u,packed v,make p len (carry p (S.carries _ _ f)) (carry p (S.carries _ _ h))
      (high u v (congrArg Prod.fst eq))⟩
  intro every
  apply levels.mpr
  intro k
  obtain ⟨z,t,o⟩ := every k
  let a := query g z
  let b := query g t
  have e : view k (child a false)=view k (child b false) :=
    congrFun (congrArg Prod.snd (o.visible none)) false
  exact ⟨(child a false,child b false),
    ⟨(o.left.2 false).mpr rfl,fun bad => Bool.false_ne_true ((o.right.2 _).mp bad)⟩,e⟩

theorem threshold_two (p : Prints task g) : ∃ z t, Opposite g 2 z t := by
  have blank : ThreeSAT.Witness [] [] :=
    ⟨⟨[],rfl,by decide,rfl⟩,(ThreeSAT.Syntax.encode_mem_language_iff []).mpr (by simp)⟩
  have start : Guard.first [] :=
    ⟨[true],⟨⟨[],rfl,by decide,rfl⟩,blank.2⟩,rfl⟩
  have f (i : Bool) := (Ports.forced blank i i).mpr ⟨rfl,Or.inr start⟩
  have len := (lengths (Ports.initial blank false true).1).2.2.1
  exact ⟨_,_,make p len (carry p (f false)) (carry p (f true)) (fun a => (all p len a a).2)⟩
end
end KnotRoundTrip.Next.Batch

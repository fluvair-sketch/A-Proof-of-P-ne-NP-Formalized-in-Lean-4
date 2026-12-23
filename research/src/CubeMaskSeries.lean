import CubeMaskRelation

/-! A fixed actual compiler and one canonical positive page for each
length. All growth from the instance to that short page is linear plus
a constant depending only on the source. The printer never materializes
the long zero-padded input. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.SAT Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {j : ℕ} {M : TM j} {x : W} {φ : CNF}

structure Setting (M : TM j) where
  q : (machine M).toTM.Q → Prop
  protects : ∀ pad, Bare.Protection (Select.packet M pad) q

namespace Setting
variable (s : Setting M)

def margin := (0+(Cylinder.desc M).length).size +
  limit (machine M) s.q + Wide.cutoff (machine M)
def page (n : ℕ) := Cylinder.code M (List.replicate (s.margin+n) false)
def arity (n : ℕ) := 2*(s.page n).length+3
def plan (x : W) := raw (machine M) s.q (s.arity x.length) x
def input (x : W) := pair (s.page x.length) (s.plan x).encode

theorem len (n : ℕ) : (s.page n).length=Cylinder.overhead M+(s.margin+n) := by
  rw [page,Cylinder.size,List.length_replicate]

theorem public_page : (fun x : W => s.page x.length)∈FP := by
  have t := ((UnaryFn.const s.margin).add (UnaryFn.length id_mem_FP)).replicate_mem_FP false
  exact mem_FP_pair (constFn_mem_FP (Cylinder.desc M))
    (Cobham.appendFn_mem_FP t (constFn_mem_FP [true]))

theorem codes : (fun x => (s.plan x).encode)∈FP :=
  printer _ _ (((UnaryFn.const 2).mul (UnaryFn.length s.public_page)).add (UnaryFn.const 3))

theorem uniform : s.input∈FP := mem_FP_pair s.public_page s.codes

theorem original (n : ℕ) : ∃ pad, Shore.page M pad=s.page n := by
  have l : (0+(Cylinder.desc M).length).size≤
      (List.replicate (s.margin+n) false).length := by
    rw [List.length_replicate,margin];omega
  obtain ⟨pad,_,hit⟩ := Cylinder.page M 0 _ l
  exact ⟨pad,hit⟩

theorem bound (n : ℕ) :
    n≤(s.page n).length ∧ limit (machine M) s.q≤(s.page n).length ∧
      Wide.cutoff (machine M)≤(s.page n).length := by
  rw [s.len,margin];omega

theorem positive (n : ℕ) : s.page n∈Shore.Q := by
  obtain ⟨pad,eq⟩ := s.original n
  let P := Select.packet M pad
  obtain ⟨C,g⟩ := Wide.prepare (s.protects pad) (Select.space M pad)
    (Select.codec M pad).fit (Shore.time_level M pad)
    ((s.bound n).2.2.trans_eq (congrArg List.length eq).symm)
  have dom : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  rw [←eq,Shore.original]
  exact ⟨dom,_,g.length,fun r _ => (Head.test_iff M pad _ r).mpr (g.law r)⟩

theorem physical (x : W) :
    ∃ pad, Shore.page M pad=s.page x.length ∧ Bare.original M pad (s.plan x) ∧
    realizes (Select.packet M pad) (s.plan x) s.q (enabled (Shore.span M pad) x) := by
  obtain ⟨pad,eq⟩ := s.original x.length
  have t : s.arity x.length=Shore.span M pad := by rw [arity,←eq,Shore.time_level]
  obtain ⟨size,price,_⟩ := s.bound x.length
  rw [←eq] at size price
  have span := Shore.time_level M pad
  have long : x.length<Shore.span M pad := by omega
  obtain ⟨wf,g⟩ := output (P:=Select.packet M pad) s.q long (Select.codec M pad).fit
  refine ⟨pad,eq,?_⟩
  rw [plan,t]
  exact ⟨⟨wf,bill span price size wf⟩,g⟩

theorem shape (is3 : φ.Is3CNF) :
    let x := φ.encode
    let p := s.page x.length
    let c := (s.plan x).encode
    p∈Shore.Q ∧ c.length≤p.length^3 ∧
    (∀ r, ¬demand p c r → Aliases.init p r) ∧
    (∀ i : Wide.Index (s.arity x.length), ¬demand p c (Wide.row i) ↔
      CNF.eval (Nat.toBits (s.arity x.length) i.1.val) φ=true) ∧
    (φ.Satisfiable ↔ ¬Coast.Good Shore.body Shore.width p c) := by
  obtain ⟨pad,eq,fee,test⟩ := s.physical φ.encode
  have v := (s.bound φ.encode.length).1
  rw [←eq] at v
  have truth := Mask.exact is3 (s.protects pad) v test
  have time : Shore.span M pad=s.arity φ.encode.length := by rw [arity,←eq,Shore.time_level]
  refine ⟨s.positive _,fee.2.trans_eq (congrArg (fun y : W => y.length^3) eq),?_⟩
  rw [eq,time] at truth
  exact truth

end Setting

theorem setup : Nonempty (Setting Bare.loop) := by
  obtain ⟨q,h⟩ := Bare.protected_loop
  exact ⟨⟨q,h⟩⟩

end
end KnotRoundTrip.Next.Saturation.Mask

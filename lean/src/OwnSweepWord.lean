import OwnSweepWordData

/-! Polynomial-time queries at arbitrary encodings of a rewind time
and position. Eligibility compares the full numbers. Query construction
uses the original field width even on noncanonical request strings. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety (leftPad leftPad_mem_FP leftPad_toBits)
open KnotRoundTrip.Next.Coast.Native (Bits query format typedInvHeader)
open scoped Classical
noncomputable section

private theorem crop (n w a : ℕ) : (Nat.toBits (n+w) a).drop n = Nat.toBits w a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,Nat.toBits,List.drop_succ_cons,ih]

theorem field_fp {w : Bits → ℕ} {a : Bits → Bits} (hw : UnaryFn w) (ha : a ∈ FP) :
    (fun z => Nat.toBits (w z) (Nat.fromBits (a z))) ∈ FP := by
  have size := UnaryFn.length ha
  apply mem_FP_of_eq (drop_mem_FP (leftPad_mem_FP (size.add hw) ha) size)
  intro z
  rw [leftPad_toBits _ (Nat.le_add_right _ _),crop]

theorem bundle_fp : bundle ∈ FP :=
  mem_FP_comp (mem_FP_comp Menu.extra_fp pairSnd_mem_FP) pairSnd_mem_FP

theorem inputField_fp : inputField ∈ FP := by
  have u := mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  exact mem_FP_comp u pairFst_mem_FP

theorem R_fp : FPPred R := by
  have u := mem_FP_comp pairFst_mem_FP bundle_fp
  have t := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have h := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have z := mem_FP_comp u pairFst_mem_FP
  have top := mem_FP_comp (mem_FP_comp u pairSnd_mem_FP) pairFst_mem_FP
  exact (sum_fp t h z).and (le_fp h top)

private theorem fixed_fp {w : Bits → ℕ} (hw : UnaryFn w) (a : ℕ) :
    (fun z => Nat.toBits (w z) a) ∈ FP := by
  have h := field_fp hw (constFn_mem_FP (Tag.pack a))
  simpa only [Tag.pack,Nat.fromBits_toBits (Nat.lt_size_self a)] using h

theorem F_fp : F ∈ FP := by
  have w : UnaryFn (fun z => 2*(pairFst z).length+3) :=
    ((UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 3)
  have u := mem_FP_comp pairFst_mem_FP bundle_fp
  have label := mem_FP_comp (mem_FP_comp u pairSnd_mem_FP) pairSnd_mem_FP
  have t := field_fp w (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  have q := field_fp w (mem_FP_comp label pairFst_mem_FP)
  have i := field_fp w (mem_FP_comp pairFst_mem_FP inputField_fp)
  have h := field_fp w (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  have one := fixed_fp w 1
  have zero := fixed_fp w 0
  have header := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP t q) i) h) one
  have slots := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) zero)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) zero)
  have word := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP header slots)
    (constFn_mem_FP [true,true,true,true])
  apply mem_FP_of_eq word
  intro z
  simp only [F,Function.comp_apply,List.cons_append,List.nil_append]

variable {j : ℕ} (A : TM j) (D s : ℕ) (mask : Bits) (Z H : ℕ)
  (q : (machine A).toTM.Q) (y r : Bits) {p : Bits}

private theorem unpack (a : ℕ) : Nat.fromBits (Tag.pack a) = a :=
  Nat.fromBits_toBits (Nat.lt_size_self _)

private theorem source
    (word : p = pair (Cylinder.desc A) (Menu.payload A D s mask (label Z H q.val y))) :
    bundle p = label Z H q.val y ∧ inputField p = Tag.pack (Park.origin A) := by
  subst p
  constructor
  · rw [bundle,Menu.extra_eq,pairSnd_pair,pairSnd_pair]
  simp only [inputField,Menu.payload,Tag.payload,Tag.write,pairSnd_pair,pairFst_pair,Tag.finish]

theorem valid
    (word : p = pair (Cylinder.desc A) (Menu.payload A D s mask (label Z H q.val y))) :
    R (pair p r) ↔ Nat.fromBits (pairFst r) + Nat.fromBits (pairSnd r) = Z ∧
      Nat.fromBits (pairSnd r) ≤ H := by
  have labelAt := (source A D s mask Z H q y word).1
  simp only [R,pairFst_pair,pairSnd_pair,labelAt,label,unpack]

theorem hit
    (word : p = pair (Cylinder.desc A) (Menu.payload A D s mask (label Z H q.val y))) :
    F (pair p r) = query (machine A) (2*p.length+3) (Nat.fromBits (pairFst r))
      (metaAt A q (Nat.fromBits (pairSnd r))) addr ink := by
  obtain ⟨labelAt,origin⟩ := source A D s mask Z H q y word
  simp only [F,pairFst_pair,pairSnd_pair,labelAt,origin,label,unpack,format,typedInvHeader,metaAt]
  rfl

/-- A canonical request inside the original linear external allowance. -/
theorem witness
    (word : p = pair (Cylinder.desc A) (Menu.payload A D s mask (label Z H q.val y)))
    (size : 2 ≤ p.length) {t h : ℕ} (time : t < 2^(2*p.length+3)) (pos : h < 2^(2*p.length+3))
    (sum : t+h = Z) (low : h ≤ H) :
    ∃ r : Bits, r.length ≤ 8*(p.length+1) ∧ R (pair p r) ∧
      F (pair p r) = query (machine A) (2*p.length+3) t (metaAt A q h) addr ink := by
  let w := 2*p.length+3
  let req := pair (Nat.toBits w t) (Nat.toBits w h)
  refine ⟨req,?_,?_,?_⟩
  · rw [show req = pair _ _ from rfl,pair_length,Nat.length_toBits,Nat.length_toBits]
    unfold w
    omega
  · rw [valid A D s mask Z H q y req word]
    unfold req w
    rw [pairFst_pair,pairSnd_pair,Nat.fromBits_toBits time,Nat.fromBits_toBits pos]
    exact ⟨sum,low⟩
  rw [hit A D s mask Z H q y req word]
  unfold req w
  rw [pairFst_pair,pairSnd_pair,Nat.fromBits_toBits time,Nat.fromBits_toBits pos]

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.R_fp
#print axioms CoastlineQ.Own.Sweep.F_fp
#print axioms CoastlineQ.Own.Sweep.valid
#print axioms CoastlineQ.Own.Sweep.hit
#print axioms CoastlineQ.Own.Sweep.witness

import ResidueSpec

/-! Relative models with simultaneous existential and modulo-three
closures. Requests are quadratically padded in the true query cost.
The common user interface U and the free column B are independent. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

def ask (D : Spec) (b : Bool) (x : W) : W :=
  [true,true,b]++pair (request D x) (List.replicate (size D x*size D x) false)

theorem asks (D : Spec) (b : Bool) : ask D b∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (mem_FP_pair (OracleControl.request_fp D)
    (((OracleControl.size_fp D).mul (OracleControl.size_fp D)).replicate_mem_FP false))

theorem room (D : Spec) (b : Bool) (x : W) :
    size D x*size D x<(ask D b x).length ∧ size D x<(ask D b x).length := by
  have l := OracleControl.length D x
  simp only [ask,List.length_append,pair_length,List.length_replicate,
    List.length_cons,List.length_nil];omega

theorem unique {E : Spec} {a b : Bool} {y : W} (p : ask D a x=ask E b y) :
    D=E ∧ a=b ∧ x=y := by
  simp only [ask,List.cons_append,List.nil_append,List.cons.injEq,true_and] at p
  have h := OracleControl.request_inj (pair_inj p.2).1
  exact ⟨h.1,p.1,h.2⟩

def layer (U B A : BooleanOracle) : BooleanOracle
  | false::v => U v
  | true::false::v => B v
  | z => decide (∃ (E : Spec) (b : Bool) (y : W), z=ask E b y ∧ answer A E b y=true)

theorem reply (U B A : BooleanOracle) (D : Spec) (b : Bool) (x : W) :
    layer U B A (ask D b x)=answer A D b x := by
  apply Bool.eq_iff_iff.mpr
  change decide (∃ (E : Spec) (a : Bool) (y : W),
    ask D b x=ask E a y ∧ answer A E a y=true)=true ↔ _
  rw [decide_eq_true_eq]
  refine ⟨?_,fun p => ⟨D,b,x,rfl,p⟩⟩
  rintro ⟨E,a,y,e,p⟩
  obtain ⟨rfl,rfl,rfl⟩ := unique e
  exact p

theorem standard (z : W) (h : ¬∃ D b x, z=ask D b x) :
    layer U B A z = match z with
      | false::v => U v
      | true::false::v => B v
      | _ => false := by
  have no (w : W) (p : ¬∃ D b x, w=ask D b x) :
      ¬∃ D b x, w=ask D b x ∧ answer A D b x=true :=
    fun ⟨d,b,x,e,_⟩ => p ⟨_,_,_,e⟩
  rcases z with _|⟨(_|_),_|⟨(_|_),z⟩⟩ <;> first | rfl | exact decide_eq_false (no _ h)

theorem shrink (U B : BooleanOracle) (z : W)
    (h : ∀ w : W, w.length < z.length → A w=C w) :
    layer U B A z=layer U B C z := by
  by_cases p : ∃ D b x, z=ask D b x
  · obtain ⟨d,b,x,rfl⟩ := p
    rw [reply,reply,answer,answer,local_score (A:=A) (B:=C) (D:=d) (x:=x)
      (fun w t => h w (t.trans (room d b x).2))]
  rw [standard z p,standard z p]

def close (U B : BooleanOracle) : BooleanOracle :=
  (measure (fun z : W => z.length)).wf.fix (C:=fun _ => Bool)
    (fun z f => layer U B (fun w => if h : w.length<z.length then f w h else false) z)

theorem open_at (U B : BooleanOracle) (z : W) :
    close U B z=layer U B (close U B) z := by
  unfold close
  rw [WellFounded.fix_eq]
  exact shrink U B z (fun w t => dite_eq_left t)

theorem copies (U B : BooleanOracle) (x : W) :
    close U B (false::x)=U x ∧ close U B (true::false::x)=B x := by
  constructor <;> rw [open_at] <;> rfl

theorem collapse (U B : BooleanOracle) :
    let A := close U B
    det A=nondet A ∧ det A=modClass 3 A ∧ det A=reducible A := by
  let A := close U B
  have all (b : Bool) : modClass (opcode b) A ⊆ reducible A := by
    intro L m
    obtain ⟨d,h⟩ := compiled m
    refine ⟨_,asks d b,fun x => ?_⟩
    rw [h]
    change close U B (ask d b x)=true ↔ _
    rw [open_at,reply,answer,decide_eq_true_eq]
  have back : reducible A⊆det A := by
    rintro L ⟨f,p,v⟩;exact OracleControl.join _ p v
  have n : nondet A⊆reducible A := by rw [←existential];exact all false
  exact ⟨Set.Subset.antisymm (OracleControl.subset A) (n.trans back),
    Set.Subset.antisymm (includes _ _ (by decide)) ((all true).trans back),
    Set.Subset.antisymm ((OracleControl.subset _).trans n) back⟩

end
end KnotRoundTrip.Next.Residue

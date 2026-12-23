import VLInventoryValid

/-! Direct counting on the full raw box. Includes malformed words and
prefixes longer than any witness. No precomputed truth label is used. -/
namespace VerifierLift.Inventory.Census
noncomputable section
open Complexity Complexity.SAT
open Source (Word)
open LivePairs (Query yes)

abbrev Short (n : ℕ) := ↥(words n)
def extend (n : ℕ) : Unit ⊕ (Bool × Short n) → Word
  | .inl _ => []
  | .inr (b,w) => b::w.val

theorem step_card (n : ℕ) : (words (n+1)).card = 1+2*(words n).card := by
  have h : (Finset.univ : Finset (Unit ⊕ (Bool × Short n))).card =
      (words (n+1)).card := by
    apply Finset.card_bij (fun i _ => extend n i)
    · rintro (a|⟨b,w⟩) _
      · exact letters.mpr (Nat.zero_le _)
      · exact letters.mpr (Nat.succ_le_succ (letters.mp w.property))
    · rintro (⟨⟩|⟨b,w⟩) _ (⟨⟩|⟨c,v⟩) _ e
      · rfl
      · contradiction
      · contradiction
      · have q := List.cons.inj (show b::w.val=c::v.val from e)
        exact congrArg Sum.inr (Prod.ext q.1 (Subtype.ext q.2))
    · rintro (_|⟨b,w⟩) mem
      · exact ⟨.inl (),Finset.mem_univ _,rfl⟩
      · have c : w.length≤n := Nat.le_of_succ_le_succ (letters.mp mem)
        exact ⟨.inr (b,⟨w,letters.mpr c⟩),Finset.mem_univ _,rfl⟩
  simpa only [Finset.card_univ,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,
    Fintype.card_bool,Short,Fintype.card_coe] using h.symm

theorem all_card (n : ℕ) : (words n).card+1=2^(n+1) := by
  induction n with
  | zero =>
    have e : words 0={[]} := by ext w;simp [letters]
    rw [e,Finset.card_singleton];rfl
  | succ n ih => rw [step_card,pow_succ _ (n+1)];omega

abbrev Signs := Bool × Bool × Bool
def unit (s : Signs) : CNF :=
  [[⟨s.1,0⟩,⟨s.2.1,0⟩,⟨s.2.2,0⟩]]
def code (s : Signs) := (unit s).encode

theorem fixed (s : Signs) : (code s).length=14 := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem unique : Function.Injective code := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ eq
  have same : unit (a,b,c)=unit (d,e,f) := CNF.encode_injective eq
  simpa [unit] using same

theorem legal (s : Signs) : (unit s).Is3CNF := by
  intro c h
  obtain rfl := List.mem_singleton.mp h
  rfl

theorem nonempty_clause {c : Clause} (size : c.length=3) :
    14≤Count.cost c ∧ (Count.cost c≤14 → ∃ s, [c]=unit s) := by
  rcases c with _|⟨a,_|⟨b,_|⟨c,_|⟨d,rest⟩⟩⟩⟩ <;> simp at size
  rw [Count.cost_eq]
  refine ⟨by omega,fun h => ⟨(a.sign,b.sign,c.sign),?_⟩⟩
  rcases a with ⟨s,i⟩
  rcases b with ⟨t,j⟩
  rcases c with ⟨u,k⟩
  simp only at h
  rw [show i=0 by omega,show j=0 by omega,show k=0 by omega]
  rfl

theorem shape (φ : CNF) (valid : φ.Is3CNF) (lim : φ.encode.length≤14) :
    φ=[] ∨ ∃ s, φ=unit s := by
  cases φ with
  | nil => exact Or.inl rfl
  | cons c rest =>
    have h := nonempty_clause (valid _ List.mem_cons_self)
    rw [CNF.encode_cons,List.length_append,List.length_append] at lim
    change Count.cost c+(CNF.encode rest).length≤14 at lim
    have emp : (CNF.encode rest).length=0 := by omega
    have eq : rest=[] := CNF.encode_injective (show (CNF.encode rest)=CNF.encode [] from
      List.length_eq_zero_iff.mp emp)
    rw [eq]
    exact Or.inr (h.2 (by omega))

def ok (s : Signs) (b : Bool) := s.1=b ∨ s.2.1=b ∨ s.2.2=b

instance (s : Signs) (b : Bool) : Decidable (ok s b) := by unfold ok;infer_instance

theorem eval (s : Signs) (b : Bool) (t : Word) :
    CNF.eval (b::t) (unit s)=true ↔ ok s b := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> cases b <;> simp [ok,unit,CNF.eval,Clause.eval,Lit.eval,Assignment.get]

abbrev Vote := {v : Signs × Bool // ok v.1 v.2}
theorem fourteen : Fintype.card Vote=14 := by decide +kernel
abbrev Index := Short 1 ⊕ Signs ⊕ (Vote × Short 13)
def entry : Index → Query
  | .inl p => ([],p.val)
  | .inr (.inl s) => (code s,[])
  | .inr (.inr (v,t)) => (code v.val.1,v.val.2::t.val)

theorem live {L : ℕ} (el : L=14) (i : Index) : entry i∈positive L := by
  refine on.mpr ?_
  rcases i with p|s|⟨v,t⟩
  · have lim := letters.mp p.property
    exact ⟨member.mpr ⟨Nat.zero_le _,lim.trans (by omega)⟩,p.val,
      ⟨⟨[],rfl,lim,rfl⟩,(ThreeSAT.Syntax.encode_mem_language_iff []).mpr (by simp)⟩,List.prefix_rfl⟩
  · have sz := fixed s
    refine ⟨member.mpr ⟨sz.le.trans el.ge,Nat.zero_le _⟩,[s.1],
      ⟨⟨unit s,rfl,by change 1≤(code s).length+1;omega,
          (eval _ _ _).mpr (Or.inl rfl)⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal s)⟩,?_⟩
    exact List.nil_prefix
  · have lim : (v.val.2::t.val).length≤14 := Nat.succ_le_succ (letters.mp t.property)
    have sz := fixed v.val.1
    exact ⟨member.mpr ⟨sz.le.trans el.ge,lim.trans el.ge⟩,v.val.2::t.val,
      ⟨⟨unit v.val.1,rfl,lim.trans (by change 14≤(code v.val.1).length+1;omega),
        (eval _ _ _).mpr v.property⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr
        (legal _)⟩,List.prefix_rfl⟩

theorem injective : Function.Injective entry := by
  have ne (s : Signs) : code s≠[] := by
    intro e;have h := fixed s;rw [e] at h;contradiction
  rintro (p|s|⟨v,t⟩) (q|r|⟨u,w⟩) e
  all_goals simp only [entry,Prod.mk.injEq,List.cons.injEq,unique.eq_iff] at e
  · exact congrArg Sum.inl (Subtype.ext e.2)
  · exact (ne _ e.1.symm).elim
  · exact (ne _ e.1.symm).elim
  · exact (ne _ e.1).elim
  · rw [e.1]
  · cases e.2
  · exact (ne _ e.1).elim
  · cases e.2
  · have vv : v=u := Subtype.ext (Prod.ext e.1 e.2.1)
    have tt : t=w := Subtype.ext e.2.2
    rw [vv,tt]

theorem surjective {L : ℕ} (el : L=14) {u : Query} (h : u∈positive L) : ∃ i, entry i=u := by
  rcases u with ⟨x,p⟩
  obtain ⟨d,w,⟨⟨φ,rfl,lim,sat⟩,syntaxOK⟩,pre⟩ := on.mp h
  obtain ⟨len,plen⟩ := member.mp d
  rw [el] at len plen
  have valid := (ThreeSAT.Syntax.encode_mem_language_iff φ).mp syntaxOK
  rcases shape φ valid len with e | ⟨s,e⟩
  · subst φ
    have b : p.length≤1 := List.IsPrefix.length_le pre |>.trans lim
    exact ⟨.inl ⟨p,letters.mpr b⟩,rfl⟩
  · subst φ
    cases p with
    | nil => exact ⟨.inr (.inl s),rfl⟩
    | cons b t =>
      obtain ⟨z,rfl⟩ := pre
      have v : ok s b := (eval _ _ (t++z)).mp sat
      exact ⟨.inr (.inr (⟨(s,b),v⟩,⟨t,letters.mpr (Nat.le_of_succ_le_succ plen)⟩)),rfl⟩

theorem total {L : ℕ} (el : L=14) : (domain L).card=1073676289 ∧ (positive L).card=229373 := by
  have size : (words 14).card=32767 := by have := all_card 14;omega
  constructor
  · rw [domain,Finset.card_product,el,size]
  · have c : (Finset.univ : Finset Index).card=(positive L).card := by
      apply Finset.card_bij (fun i _ => entry i)
      · exact fun i _ => live el i
      · exact fun _ _ _ _ e => injective e
      · exact fun _ h => by obtain ⟨i,e⟩ := surjective el h;exact ⟨i,Finset.mem_univ _,e⟩
    rw [← c, Finset.card_univ]
    simp only [Index,Short,Signs,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      fourteen,Fintype.card_coe]
    have a := all_card 1
    have b := all_card 13
    omega

end
end VerifierLift.Inventory.Census

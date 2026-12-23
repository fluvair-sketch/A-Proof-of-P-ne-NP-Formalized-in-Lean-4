import ThirdTail

/-! At the next bit the shared unary prefix leaves strictly less
than 26 encoded bits after the first tail clause. In a 3-CNF
no such clause can involve a variable of index at least six. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT VerifierLift.Count
open scoped Classical
noncomputable section

theorem prefix_word {x y p u : Bits} (h : x=p++u) (len : y.length=x.length)
    (a : agrees x y (p.length+1)) : p <+: y := by
  apply List.prefix_iff_eq_take.mpr
  have le : p.length≤y.length := by rw [len,h,List.length_append];omega
  refine List.ext_getElem (by rw [List.length_take,min_eq_left le]) ?_
  intro i l r
  have e := a (i+1) (Nat.succ_lt_succ l)
  have t : i<y.length := l.trans_le le
  rw [h,tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,
    List.getElem?_append_left l,List.getElem?_eq_getElem l,List.getElem?_eq_getElem t] at e
  rw [List.getElem_take]
  change Γ.ofBool p[i]=Γ.ofBool y[i] at e
  cases u : p[i] <;> cases v : y[i] <;> first | rfl | (rw [u,v] at e;contradiction)

theorem split_tail {π ψ : CNF} {r : ℕ} (p : π.Is3CNF) (q : ψ.Is3CNF)
    (l : (pairWord ψ).length=(pairWord (old π r)).length)
    (a : agrees (pairWord (old π r)) (pairWord ψ) (cursor π r+1)) :
    ∃ τ : CNF, ψ=π++τ ∧ τ.Is3CNF ∧ τ.encode.length=40+2*r ∧
      ∃ z : Bits, τ.encode=tag r++(true::z) := by
  obtain ⟨u,h⟩ := longer_edge π r
  have b : segment π r++[true] <+: pairWord ψ :=
    prefix_word (u:=u) (by rw [h,List.append_assoc];rfl) l
      (by rw [List.length_append];exact a)
  obtain ⟨w,hw⟩ := b
  rw [List.append_assoc] at hw
  obtain ⟨rem,eq,rest⟩ := PrefixParse.peel (x:=π.encode++tag r) (y:=ψ.encode)
    (z:=[true]++w) (w:=[true,true]) hw
  obtain ⟨z,rfl⟩ : ∃ z : Bits, rem=true::z := by
    cases rem with
    | nil => change true::w=false::true::[true,true] at rest;cases rest
    | cons b rem =>
      rw [pair_cons_eq] at rest
      exact ⟨rem,by rw [←(List.cons.inj rest).1]⟩
  rw [List.append_assoc] at eq
  obtain ⟨τ,rfl,v⟩ := PrefixParse.formula p q eq.symm
  have t : τ.Is3CNF := fun c hc => q c (List.mem_append_right _ hc)
  refine ⟨τ,rfl,t,?_,z,v.symm⟩
  rw [pairWord,pairWord,pair_length,pair_length,CNF.encode_append,List.length_append,
    (raw_size π r).1] at l
  omega

theorem long_literal {l : Lit} {u v : Bits} {r : ℕ} (e :
    Clause.encode [l]++u=[true,true]++List.replicate (2*r) true++(true::v)) :
    r<l.var := by
  simp only [Clause.encode_cons',Clause.encode_nil,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append,List.cons.injEq] at e
  have eq := congrArg (fun z : Bits => z[2*l.var]?) e.2.2
  change (List.replicate (2*l.var) true ++ (false::true::u))[2*l.var]? =
    (List.replicate (2*r) true ++ true::v)[2*l.var]? at eq
  rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self] at eq
  change some false=(List.replicate (2*r) true ++ true::v)[2*l.var]? at eq
  by_contra! le
  rcases le.eq_or_lt with h|lt
  · rw [h,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self] at eq
    exact Bool.false_ne_true (Option.some.inj eq)
  · rw [List.getElem?_append_left (by rw [List.length_replicate];omega),
      List.getElem?_eq_getElem (by rw [List.length_replicate];omega),List.getElem_replicate] at eq
    exact Bool.false_ne_true (Option.some.inj eq)

theorem parse_tail {τ : CNF} {z : Bits} {r : ℕ} (legal : τ.Is3CNF)
    (len : τ.encode.length=40+2*r) (eq : τ.encode=tag r++(true::z)) :
    ∃ (l : Lit) (rest : CNF), τ=[Lit.pos 0,Lit.negVar 0,l]::rest ∧
      rest.Is3CNF ∧ rest.encode.length<26 := by
  cases τ with
  | nil => rw [CNF.encode_nil,List.length_nil] at len;omega
  | cons c rest =>
    obtain ⟨three,ok⟩ := CNF.is3CNF_cons.mp legal
    rcases c with _|⟨a,_|⟨b,_|⟨l,_|⟨d,more⟩⟩⟩⟩ <;> simp at three
    rw [CNF.encode_cons,tag,List.append_assoc,List.append_assoc] at eq
    rw [PrefixParse.literal a,PrefixParse.literal (Lit.pos 0)] at eq
    obtain ⟨e,f⟩ := pair_inj eq
    obtain rfl := Lit.encodeRaw_injective e
    rw [PrefixParse.literal b,PrefixParse.literal (Lit.negVar 0)] at f
    obtain ⟨g,u⟩ := pair_inj f
    obtain rfl := Lit.encodeRaw_injective g
    rw [Clause.encode_nil,List.nil_append] at u
    have size := long_literal (l:=l) (r:=r) u
    refine ⟨l,rest,rfl,ok,?_⟩
    have k : (Clause.encode [Lit.pos 0,Lit.negVar 0,l]).length+2=14+2*(0+0+l.var) :=
      VerifierLift.Count.cost_eq (Lit.pos 0) (Lit.negVar 0) l
    rw [CNF.encode_cons,List.length_append,List.length_append] at len
    simp only [List.length_cons,List.length_nil] at len
    omega

theorem small {τ : CNF} (legal : τ.Is3CNF) (size : τ.encode.length<26)
    (c : Clause) (mem : c∈τ) (l : Lit) (hit : l∈c) : l.var<6 := by
  have len := legal c mem
  have cap := (len_member mem).trans_lt size
  rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨e,more⟩⟩⟩⟩ <;> simp at len
  rw [cost_eq] at cap
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl <;> omega

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.split_tail
#print axioms Elevator.Third.Tail.parse_tail
#print axioms Elevator.Third.Tail.small

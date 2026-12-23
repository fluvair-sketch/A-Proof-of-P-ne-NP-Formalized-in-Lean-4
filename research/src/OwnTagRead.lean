import OwnTag

/-! Exact decoding of the chosen physical forbid row, including the
tag, address order, terminal state and output marker convention. -/
namespace CoastlineQ.Own.Tag
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section

def slots : Addr := Tickets.two (.out 1) (.work 0)
def letters : Ink := Tickets.two Γ.one Γ.start
def info {Q : Type} (z : Label) (q : Q) : Meta Q := ⟨q,z.inp,z.work,1⟩

theorem distinct : Function.Injective slots := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem danger : dangerB slots letters=true :=
  (dangerB_correct _ _).mpr ⟨0,rfl,rfl⟩

theorem bounded {w : ℕ} (p : 0<w) (i : Fin 2) :
    addressAtMost (2^w-1) (slots i) := by
  fin_cases i
  · exact Nat.le_sub_one_of_lt (Nat.one_lt_two_pow p.ne')
  exact Nat.zero_le _

private theorem field (pre suf : Bits) {w n k : ℕ} (fit : n<2^w) (off : k=pre.length) :
    readNatField (pre ++ Nat.toBits w n ++ suf) k w=n := by
  rw [readNatField,off,List.append_assoc,List.drop_left]
  have e : (Nat.toBits w n ++ suf).take w=Nat.toBits w n := by
    simpa only [Nat.length_toBits] using (show (Nat.toBits w n ++ suf).take (Nat.toBits w n).length=Nat.toBits w n from List.take_left)
  rw [e,Nat.fromBits_toBits fit]

private theorem flag (pre suf : Bits) {a : Bool} {k : ℕ} (off : k=pre.length) :
    ((pre ++ (a::suf))[k]?).getD false=a := by
  rw [off,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

def Fits (w : ℕ) (z : Label) :=
  z.time<2^w ∧ z.state<2^w ∧ z.inp<2^w ∧ z.work<2^w ∧ 0<w

variable {w : ℕ} {z : Label}

theorem fields (fit : Fits w z) :
    readNatField (row w z) 0 2=2 ∧
    readNatField (row w z) 2 w=z.time ∧
    readNatField (row w z) (2+w) w=z.state ∧
    readNatField (row w z) (2+2*w) w=z.inp ∧
    readNatField (row w z) (2+3*w) w=z.work ∧
    readNatField (row w z) (2+4*w) w=1 ∧
    ((row w z)[2+5*w]?).getD false=true ∧
    readNatField (row w z) (2+5*w+1) w=1 ∧
    ((row w z)[2+5*w+(w+1)]?).getD false=false ∧
    readNatField (row w z) (2+5*w+(w+1)+1) w=0 ∧
    readNatField (row w z) (2+5*w+2*(w+1)) 2=1 ∧
    readNatField (row w z) (2+5*w+2*(w+1)+2) 2=3 := by
  obtain ⟨a,b,c,d,p⟩ := fit
  have one : 1<2^w := Nat.one_lt_two_pow p.ne'
  let t := Nat.toBits w z.time
  let s := Nat.toBits w z.state
  let i := Nat.toBits w z.inp
  let h := Nat.toBits w z.work
  let l := Nat.toBits w 1
  let r := Nat.toBits w 0
  let u := [false,true,true,true,false,false,false,false]
  let hd := [true,false]++t++s++i++h++l
  let addr := hd++[true]++l++[false]++r
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have e := field [true,false] (s++i++h++l++[true]++l++[false]++r++u) a (k:=2) rfl
    simpa only [row,t,s,i,h,l,r,u,List.append_assoc] using e
  · have e := field ([true,false]++t) (i++h++l++[true]++l++[false]++r++u) b
      (k:=2+w) (by simp [t,Nat.length_toBits];omega)
    simpa only [row,t,s,i,h,l,r,u,List.append_assoc] using e
  · have e := field ([true,false]++t++s) (h++l++[true]++l++[false]++r++u) c
      (k:=2+2*w) (by simp [t,s,Nat.length_toBits];omega)
    simpa only [row,t,s,i,h,l,r,u,List.append_assoc] using e
  · have e := field ([true,false]++t++s++i) (l++[true]++l++[false]++r++u) d
      (k:=2+3*w) (by simp [t,s,i,Nat.length_toBits];omega)
    simpa only [row,t,s,i,h,l,r,u,List.append_assoc] using e
  · have e := field ([true,false]++t++s++i++h) ([true]++l++[false]++r++u) one
      (k:=2+4*w) (by simp [t,s,i,h,Nat.length_toBits];omega)
    simpa only [row,t,s,i,h,l,r,u,List.append_assoc] using e
  · have e := flag hd (l++[false]++r++u) (k:=2+5*w) (a:=true)
      (by simp [hd,t,s,i,h,l,Nat.length_toBits];omega)
    simpa only [row,hd,t,s,i,h,l,r,u,List.append_assoc,List.cons_append,List.nil_append] using e
  · have e := field (hd++[true]) ([false]++r++u) one (k:=2+5*w+1)
      (by simp [hd,t,s,i,h,l,Nat.length_toBits];omega)
    simpa only [row,hd,t,s,i,h,l,r,u,List.append_assoc] using e
  · have e := flag (hd++[true]++l) (r++u) (k:=2+5*w+(w+1)) (a:=false)
      (by simp [hd,t,s,i,h,l,Nat.length_toBits];omega)
    simpa only [row,hd,t,s,i,h,l,r,u,List.append_assoc,List.cons_append,List.nil_append] using e
  · exact field (hd++[true]++l++[false]) u (Nat.two_pow_pos w)
      (by simp [hd,t,s,i,h,l,Nat.length_toBits];omega)
  · have e := field addr [true,true,false,false,false,false] (by decide : 1<2^2)
      (k:=2+5*w+2*(w+1)) (by simp [addr,hd,t,s,i,h,l,r,Nat.length_toBits];omega)
    change readNatField (addr++u) _ _=_
    rw [List.append_assoc] at e
    exact e
  · have e := field (addr++[false,true]) [false,false,false,false] (by decide : 3<2^2)
      (k:=2+5*w+2*(w+1)+2) (by simp [addr,hd,t,s,i,h,l,r,Nat.length_toBits];omega)
    change readNatField (addr++u) _ _=_
    rw [List.append_assoc,List.append_assoc] at e
    exact e

theorem read {Q : Type} {state : ℕ → Option Q} {q : Q}
    (fit : Fits w z) (code : state z.state=some q) :
    decodeTrialBits (k:=2) w state (row w z)=some (.forbid z.time (info z q) slots letters) := by
  obtain ⟨tag,t,s,i,h,o,fst,a,snd,b,u,v⟩ := fields fit
  simp only [decodeTrialBits,length,ne_eq,not_true_eq_false,ite_false,tag,s,code,Option.bind_some,
    Option.bind_eq_bind,t,i,h,o]
  congr 2
  · funext k
    fin_cases k
    · simp only [Fin.zero_eta,Nat.zero_mul,Nat.add_zero,fst,a,ite_true];rfl
    change (if ((row w z)[2+5*w+1*(w+1)]?).getD false then _ else _)=_
    rw [Nat.one_mul,snd,b];rfl
  · funext k
    fin_cases k
    · simp only [rowIndex,Fin.zero_eta,Nat.mul_zero,Nat.add_zero,u];rfl
    · simp only [rowIndex,Nat.mul_one,v];rfl

end
end CoastlineQ.Own.Tag
#print axioms CoastlineQ.Own.Tag.read

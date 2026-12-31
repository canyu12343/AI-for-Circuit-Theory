import Std
/- Block preservation for a signed sum of powers of two, after independent
common clearing of negative exponents in the old and new assignments. -/
namespace Safe.Block

structure Atom where
  c : Int
  old : Nat
  fresh : Nat

def eval (e : Atom → Nat) : List Atom → Int
  | [] => 0
  | x::xs => x.c * 2^(e x) + eval e xs

theorem eval_append (e : Atom → Nat) (L R : List Atom) :
    eval e (L++R)=eval e L+eval e R := by
  induction L with
  | nil => simp [eval]
  | cons h l ih => rw [List.cons_append,eval,eval,ih];omega

/-- Control only adjacent exponent differences no larger than D. -/
inductive Local (D : Nat) : List Atom → Prop where
  | nil : Local D []
  | one (x : Atom) : Local D [x]
  | more {x y : Atom} {L : List Atom} (order : x.old ≤ y.old)
      (nearby : y.old ≤ x.old+D → x.old+y.fresh=y.old+x.fresh)
      (tail : Local D (y::L)) : Local D (x::y::L)

theorem Local.least {D : Nat} {x : Atom} {L : List Atom} (h : Local D (x::L)) :
    ∀ y ∈ x::L, x.old ≤ y.old := by
  induction L generalizing x with
  | nil => simp
  | cons z l ih =>
    cases h with
    | more ord _ rest =>
      intro y hy
      rcases List.mem_cons.mp hy with h|h
      · rw [h];omega
      · exact Nat.le_trans ord (ih rest y h)

def Aligned (l : List Atom) := ∃ i j : Nat, ∀ x∈l, x.old+i=x.fresh+j

def Cut (D : Nat) (l : List Atom) : Prop :=
  ∃ a b : List Atom, ∃ e : Nat, l=a++b ∧ a≠[] ∧ b≠[] ∧ Local D a ∧ Local D b ∧
      (∀ x∈a, x.old≤e) ∧ (∀ x∈b, e+D+1≤x.old)

theorem dichotomy {D : Nat} {l : List Atom} (h : Local D l) : Aligned l ∨ Cut D l := by
  induction h with
  | nil => exact .inl ⟨0,0,by simp⟩
  | one x => exact .inl ⟨x.fresh,x.old,by simp [Nat.add_comm]⟩
  | @more x y L order near rest ih =>
    by_cases small : y.old ≤ x.old + D
    · have ee := near small
      rcases ih with ⟨i,j,hij⟩|⟨a,b,e,he,na,nb,va,vb,lo,hi⟩
      · left
        have := hij y List.mem_cons_self
        exact ⟨i,j,List.forall_mem_cons.mpr ⟨by omega,hij⟩⟩
      right
      cases a with
      | nil => exact (na rfl).elim
      | cons z Z =>
        rw [List.cons_append] at he
        have ez := (List.cons.inj he).1
        subst z
        have yl := lo y List.mem_cons_self
        exact ⟨x::y::Z,b,e,by rw [List.cons_append,he,List.cons_append],by simp,nb,
          .more order near va,vb,List.forall_mem_cons.mpr ⟨by omega,lo⟩,hi⟩
    · right
      refine ⟨[x],y::L,x.old,rfl,by simp,by simp,.one x,rest,by simp,?_⟩
      intro z hz
      have := rest.least z hz
      omega

theorem translate {l : List Atom} {i j : Nat} (ok : ∀ x∈l, x.old+i=x.fresh+j) :
    eval Atom.old l*2^i=eval Atom.fresh l*2^j := by
  induction l with
  | nil => simp [eval]
  | cons x l ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [eval,eval,Int.add_mul,Int.add_mul,ih tail,Int.mul_assoc,
        Int.mul_assoc,←Int.pow_add,←Int.pow_add,head]

theorem aligned_zero {l : List Atom} (h : Aligned l) (z : eval Atom.old l=0) :
    eval Atom.fresh l=0 := by
  obtain ⟨i,j,ok⟩ := h
  have he := translate ok
  rw [z,Int.zero_mul] at he
  have pos := Int.pow_pos (by decide : (0:Int)<2) (m:=j)
  exact (Int.mul_eq_zero.mp he.symm).resolve_right (by omega)

theorem high_dvd {l : List Atom} {v : Nat} (hi : ∀ x∈l, v≤x.old) :
    (2:Int)^v ∣ eval Atom.old l := by
  induction l with
  | nil => exact ⟨0,by simp [eval]⟩
  | cons x l ih =>
    obtain ⟨le,lrest⟩ := List.forall_mem_cons.mp hi
    obtain ⟨p,eq⟩ := Nat.exists_eq_add_of_le le
    rw [eval,eq,Int.pow_add]
    exact Int.dvd_add ⟨x.c*2^p,by grind⟩ (ih lrest)

def Bounded (w : Nat) (xs : List Atom) := ∀ x∈xs, -(2:Int)^w<x.c ∧ x.c<2^w

theorem term_bound {x : Atom} {w e : Nat} (hc : -(2:Int)^w<x.c ∧ x.c<2^w) (he : x.old≤e) :
    -(2:Int)^(w+e)<x.c*2^x.old ∧ x.c*2^x.old<2^(w+e) := by
  rw [Int.pow_add]
  have p := Int.pow_pos (by decide : (0:Int)<2) (m:=x.old)
  have a := Int.mul_lt_mul_of_pos_right hc.1 p
  rw [Int.neg_mul] at a
  have b := Int.mul_lt_mul_of_pos_right hc.2 p
  have h : (2:Int)^x.old≤2^e := by
    by_cases eq : x.old=e
    · rw [eq];omega
    have := Int.pow_lt_pow_of_lt (a:=2) (by decide) (show x.old<e by omega)
    omega
  have pos := Int.pow_pos (by decide : (0:Int)<2) (m:=w)
  have := Int.mul_le_mul_of_nonneg_left h (show (0:Int)≤2^w by omega)
  omega

theorem mass {l : List Atom} {w e : Nat} (hc : Bounded w l) (lo : ∀ x∈l, x.old≤e) :
    let B := (l.length:Int)*(2^(w+e)-1);
    -B ≤ eval Atom.old l ∧ eval Atom.old l ≤ B := by
  induction l with
  | nil => simp [eval]
  | cons x l ih =>
    obtain ⟨c,cs⟩ := List.forall_mem_cons.mp hc
    obtain ⟨u,us⟩ := List.forall_mem_cons.mp lo
    have term := term_bound c u
    have tails := ih cs us
    simp only [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,eval]
    omega

theorem low_bound {l : List Atom} {w h e : Nat}
    (hc : Bounded w l) (lo : ∀ x∈l, x.old≤e) (len : l.length≤2^(h+1)) :
    -(2:Int)^(e+(w+h)+1)<eval Atom.old l ∧ eval Atom.old l<2^(e+(w+h)+1) := by
  have m := mass hc lo
  have cast : (l.length:Int) ≤ 2^(h+1) := by
    have t : ((2^(h+1):Nat):Int) = (2:Int)^(h+1) := by rw [Int.natCast_pow];rfl
    omega
  have p := Int.pow_pos (by decide : (0:Int)<2) (m:=w+e)
  have q := Int.pow_pos (by decide : (0:Int)<2) (m:=h+1)
  have big := Int.mul_le_mul_of_nonneg_right cast (by omega : (0:Int)≤2^(w+e)-1)
  rw [Int.mul_sub ((2:Int)^(h+1)),Int.mul_one] at big
  rw [show e+(w+h)+1=h+1+(w+e) by omega, Int.pow_add]
  omega

theorem separate {a b : List Atom} {w h e : Nat} (hc : Bounded w a)
    (lo : ∀ x∈a, x.old≤e) (hi : ∀ x∈b, e+(w+h)+1≤x.old)
    (len : a.length≤2^(h+1)) (z : eval Atom.old (a++b)=0) :
    eval Atom.old a=0 ∧ eval Atom.old b=0 := by
  rw [eval_append] at z
  have bound := low_bound hc lo len
  have hd := high_dvd hi
  have nn : ¬0<eval Atom.old b := fun p => by have := Int.le_of_dvd p hd;omega
  have np : ¬eval Atom.old b<0 := by
    intro n
    have p : 0< -eval Atom.old b := by omega
    have := Int.le_of_dvd p (Int.dvd_neg.mpr hd)
    omega
  omega

theorem preserve {l : List Atom} {w h : Nat} (shape : Local (w+h) l)
    (hc : Bounded w l) (len : l.length≤2^(h+1)+1) (z : eval Atom.old l=0) :
    eval Atom.fresh l=0 := by
  rcases dichotomy shape with align|⟨a,b,e,eq,na,nb,va,vb,lo,hi⟩
  · exact aligned_zero align z
  subst l
  have ha := List.length_pos_iff.mpr na
  have hb := List.length_pos_iff.mpr nb
  rw [List.length_append] at len
  have ca : Bounded w a := fun x hx => hc x (List.mem_append_left b hx)
  have cb : Bounded w b := fun x hx => hc x (List.mem_append_right a hx)
  obtain ⟨za,zb⟩ := separate ca lo hi (by omega) z
  have ea := preserve va ca (by omega) za
  have eb := preserve vb cb (by omega) zb
  rw [eval_append,ea,eb,Int.zero_add]
termination_by l.length
decreasing_by all_goals rw [eq,List.length_append];omega

#print axioms preserve
end Safe.Block

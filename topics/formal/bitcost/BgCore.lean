import BgBook

namespace LP
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

theorem sum_perm {α:Type} {X Y:List α} (p:X.Perm Y) (f:α→Nat) :
    (X.map f).sum=(Y.map f).sum:=by
  induction p with
  | nil=>rfl
  | cons a _ ih=>simp only [List.map_cons,List.sum_cons,ih]
  | swap a b l=>simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ h k=>exact h.trans k

def dist (u v:Nat) := u-v+(v-u)
def order (u v:Nat) := ord 11 (dist u v)

theorem ord_le (k a:Nat) : ord k a ≤ k:=by
  induction k generalizing a with
  | zero=>exact Nat.le_refl 0
  | succ k ih=>rw [ord]; split <;> have:=ih (a/2) <;> omega

theorem ord_odd {a p k:Nat} (h:a%2=1) (l:p≤k) : ord k (2^p*a)=p:=by
  induction k generalizing p with
  | zero=>obtain rfl:p=0:=by omega
          rfl
  | succ k ih=>
    cases p with
    | zero=>simp [ord,h]
    | succ p=>
      rw [Nat.pow_succ',Nat.mul_assoc,ord,ite_eq_right (by omega)]
      rw [Nat.mul_div_cancel_left _ (by decide),ih (by omega)]
      omega

def Tag (x:Nat) := x<2048 ∧ x%2=1
instance (x:Nat) : Decidable (Tag x):=by unfold Tag;infer_instance

def Optional (x:Nat) := Tag x ∧ x≠1 ∧ x∉T
instance (x:Nat) : Decidable (Optional x):=by unfold Optional;infer_instance

def predCarry (x y z g:Nat) :=
  if width x+g<width z ∧ width y<width z then 1 else 0

/-- An ordinary gate is represented by the three labels, a low-bit
    saving and a carry saving. Gates with no low-bit saving are relaxed. -/
structure Step where
  x:Nat
  y:Nat
  z:Nat
  g:Nat
  a:Nat

abbrev Path := List Step
def outputs (L:Path) := L.map Step.z
def debit (c:Step) := c.g+c.a
def slack (c:Step) := max (order c.z 1) (max (order c.z c.x) (order c.z c.y)) + 1 - debit c

structure Sound (c:Step) : Prop where
  tagX:Tag c.x
  tagY:Tag c.y
  tagZ:Tag c.z
  nx:c.x≠c.z
  ny:c.y≠c.z
  bound:c.g≤11
  flag:c.a≤1
  shape:0<c.g→dist c.z c.y=2^c.g*c.x ∧ c.a=predCarry c.x c.y c.z c.g

variable {c:Step} {L:Path} {H:List Nat} {A v d:Nat} {nine:Bool}

theorem Sound.identity (s:Sound c) (p:0<c.g) :
    order c.z c.y=c.g ∧ dist c.z c.y >>> c.g=c.x:=by
  have e:=(s.shape p).1
  rw [order,e,ord_odd s.tagX.2 s.bound,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  exact ⟨rfl,rfl⟩

theorem Sound.even4 (s:Sound c) (p:2≤c.g) : dist c.z c.y % 4=0:=by
  rw [(s.shape (by omega)).1]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 p) (Nat.dvd_mul_right _ _))

theorem Sound.payment (s:Sound c) (test:localTest nine H A c.z c.y=true)
    (a:avail nine H c.x=true) (k:skip H c.x c.y c.z=false) (b:2≤rate H A c.z) :
    debit c≤lower H A c.x c.y c.z:=by
  have ra:rate H A c.z≤lower H A c.x c.y c.z:=Nat.le_add_right _ _
  have f:=s.flag
  by_cases e:c.g+1≤rate H A c.z
  · unfold debit;omega
  have p:0<c.g:=by omega
  have nz:dist c.z c.y≠0:=by have:=s.ny;unfold dist;omega
  have oo:=s.identity p
  have e4:=s.even4 (by omega)
  unfold localTest at test
  dsimp only at test
  rw [←show dist c.z c.y=c.z-c.y+(c.y-c.z) from rfl] at test
  rw [ite_eq_right (by omega)] at test
  rw [show ord 11 (dist c.z c.y)=c.g from oo.1,ite_eq_right e,oo.2] at test
  simp only [a,k,beq_eq_false_iff_ne.mpr s.nx,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,ite_false,decide_eq_true_eq] at test
  rw [debit,(s.shape p).2]
  exact test

def Here (nine:Bool) (H L:List Nat) (x:Nat) :=
  x∈L ∨ x∈roots nine ∧ x∉H

inductive Ready (nine:Bool) (H:List Nat) : Path→Prop where
  | nil : Ready nine H []
  | cons {c:Step} {L:Path} (tail:Ready nine H L) (s:Sound c)
      (px:Here nine H (outputs L) c.x) (py:Here nine H (outputs L) c.y)
      (k:skip H c.x c.y c.z=false) : Ready nine H (c::L)

theorem Here.pool_mem {u:Nat} (h:Here nine H (outputs L) u) (sub:outputs L⊆required H) :
    u∈pool nine H:=by
  rw [pool,List.mem_append]
  exact h.elim (fun a=>Or.inr (sub a)) (fun a=>Or.inl a.1)

theorem Ready.all_sound (h:Ready nine H L) : ∀c∈L,Sound c:=by
  induction h with
  | nil=>simp
  | @cons c L _ s _ _ _ ih=>
    intro t m
    rcases List.mem_cons.mp m with rfl|a
    · exact s
    exact ih t a

theorem Ready.sub (h:Ready nine H L) (sub:outputs L⊆required H) :
    ∀c∈L,c.x∈pool nine H ∧ c.y∈pool nine H:=by
  induction h with
  | nil=>simp
  | @cons c L _ _ px py _ ih=>
    have sb:outputs L⊆required H:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    intro t m
    rcases List.mem_cons.mp m with rfl|a
    · exact ⟨px.pool_mem sb,py.pool_mem sb⟩
    exact ih sb t a

theorem Ready.eight (h:Ready true H L) : Ready false H L:=by
  have rr:roots true⊆roots false:=by decide +kernel
  have expand {L:List Nat} {x:Nat} (m:Here true H L x) : Here false H L x:=
    m.elim Or.inl fun t=>Or.inr ⟨rr t.1,t.2⟩
  induction h with
  | nil=>exact .nil
  | cons _ s x y k ih=>exact .cons ih s (expand x) (expand y) k

end LP

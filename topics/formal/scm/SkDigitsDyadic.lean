import SkDigits

/- A signed term at integer exponent i denotes a dyadic power.  Everything
   is checked using integer arithmetic after multiplication by 2^k. -/
namespace Single
open Digits

namespace Dyadic

abbrev Raw := List (Bool × Int)

def sign (s:Bool) (x:Int) : Int := if s then x else -x

def move (s:Bool) (δ:Int) (u:Raw) : Raw :=
  u.map fun x => (if s then x.1 else !x.1, x.2+δ)

/-- Non-negativity is established before using the natural exponent. -/
def Valid (u:Raw) (δ:Int) := ∀x∈u,0≤x.2+δ

def clear (u:Raw) (δ:Int) : List (Bool × Nat) :=
  u.map fun x => (x.1,(x.2+δ).toNat)

/-- A sufficiently large common denominator scales the entire list.
    The bound on that denominator depends on the actual circuit. -/
def Value (u:Raw) (x:Int) :=
  ∃m:Nat,∀k:Nat,m≤k → Valid u k ∧ ss (clear u k)=dot k*x

variable {u v:Raw} {s:Bool} {x y δ ε:Int} {t:List Nat} {k:Nat}

theorem sign_mul (s:Bool) (x y:Int) : sign s (x*y)=x*sign s y:=by
  cases s <;> simp [sign,Int.mul_neg]

theorem move_length (s:Bool) (δ:Int) (u:Raw) : (move s δ u).length=u.length:=by
  simp [move]

theorem valid_move : Valid (move s δ u) ε ↔ Valid u (δ+ε):=by
  constructor
  · intro h x mx
    have g:=h _ (List.mem_map.mpr ⟨x,mx,rfl⟩)
    change 0≤x.2+δ+ε at g;omega
  intro h x mx
  obtain ⟨y,my,rfl⟩:=List.mem_map.mp mx
  have:=h y my
  change 0≤y.2+δ+ε
  omega

theorem valid_append : Valid (u++v) δ ↔ Valid u δ ∧ Valid v δ:=by
  constructor
  · intro h
    exact ⟨fun x m=>h x (List.mem_append.mpr (.inl m)),
      fun x m=>h x (List.mem_append.mpr (.inr m))⟩
  intro h x m
  exact (List.mem_append.mp m).elim (h.1 x) (h.2 x)

theorem ss_append (l r:List (Bool × Nat)) : ss (l++r)=ss l+ss r:=by
  induction l with
  | nil=>simp [ss]
  | cons x l ih=>
    obtain ⟨b,i⟩:=x
    rw [List.cons_append,ss_cons,ss_cons,ih,Int.add_assoc]

theorem clear_move (s:Bool) (δ ε:Int) (u:Raw) :
    ss (clear (move s δ u) ε)=sign s (ss (clear u (δ+ε))):=by
  induction u with
  | nil=>simp [ss,clear,move,sign]
  | cons x u ih=>
    obtain ⟨b,i⟩:=x
    change ss ((if s then b else !b,(i+δ+ε).toNat)::clear (move s δ u) ε)=
      sign s (ss ((b,(i+(δ+ε)).toNat)::clear u (δ+ε)))
    rw [ss_cons,ss_cons,ih,Int.add_assoc]
    cases s <;> cases b <;> simp [sign,Int.neg_add]

theorem clear_append (u v:Raw) (δ:Int) :
    ss (clear (u++v) δ)=ss (clear u δ)+ss (clear v δ):=by
  unfold clear
  rw [List.map_append,ss_append]

theorem value_root : Value [(true,0)] 1:=by
  refine ⟨0,?_⟩
  intro k _
  simp [Valid,clear,ss]

theorem dot_add (i j:Nat) : dot (i+j)=dot i*dot j:=Int.pow_add _ _ _

theorem ds_add (k:Nat) (t:List Nat) :
    ds (t.map (fun i=>k+i))=dot k*ds t:=by
  induction t with
  | nil=>simp [ds]
  | cons i t ih=>
    rw [List.map_cons,ds_cons,dot_add,ih,ds_cons,Int.mul_add]

/-- Even a single valid common denominator suffices for rigidity.  Its
    removal recovers the actual exponents, including their signs. -/
theorem cleared_rigid (ht:t.Pairwise (fun i j=>i+2≤j ∨ j+2≤i))
    (valid:Valid u k) (eq:ss (clear u k)=dot k*ds t) (hb:u.length≤t.length) :
    u.Perm (t.map fun (i:Nat)=>(true,(i:Int))):=by
  rw [←ds_add] at eq
  have gap:(t.map (fun i=>k+i)).Pairwise (fun i j=>i+2≤j ∨ j+2≤i):=by
    apply List.pairwise_map.mpr
    exact ht.imp (by intros;omega)
  have per:=rigid_two gap eq (by simp only [clear,List.length_map];exact hb)
  let lower:Bool × Nat → Bool × Int:=fun x=>(x.1,(x.2:Int)-k)
  have p:=per.map lower
  have a:(clear u k).map lower=u:=by
    rw [clear,List.map_map]
    conv => rhs; rw [←List.map_id u]
    apply List.map_congr_left
    intro x mx
    have:=valid x mx
    apply Prod.ext
    · rfl
    change (((x.2+k).toNat:Int)-k)=x.2
    omega
  have b:((t.map (fun i=>k+i)).map (fun i=>(true,i))).map lower=
      t.map (fun (i:Nat)=>(true,(i:Int))):=by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i _
    apply Prod.ext
    · rfl
    change (↑(k+i):Int)-k=↑i
    omega
  rwa [a,b] at p

theorem rigid (ht:t.Pairwise (fun i j=>i+2≤j ∨ j+2≤i))
    (h:Value u (ds t)) (hb:u.length≤t.length) :
    u.Perm (t.map fun (i:Nat)=>(true,(i:Int))):=by
  obtain ⟨k,hk⟩:=h
  obtain ⟨valid,eq⟩:=hk k (Nat.le_refl _)
  exact cleared_rigid ht valid eq hb

theorem weight (ht:t.Pairwise (fun i j=>i+2≤j ∨ j+2≤i))
    (h:Value u (ds t)) : t.length≤u.length:=by
  obtain ⟨k,hk⟩:=h
  have eq:=(hk k (Nat.le_refl _)).2
  rw [←ds_add] at eq
  have gap:(t.map (fun i=>k+i)).Pairwise (fun i j=>i+2≤j ∨ j+2≤i):=by
    apply List.pairwise_map.mpr
    exact ht.imp (by intros;omega)
  have le:=weight_two gap eq
  simpa only [clear,List.length_map] using le

#print axioms rigid
#print axioms weight
end Dyadic
end Single

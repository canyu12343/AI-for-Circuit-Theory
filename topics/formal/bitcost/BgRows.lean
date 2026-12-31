import BgCheck
namespace LP
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000

def Covered (nine:Bool) (H:List Nat) (v:Nat) :=
  ∃A d:Nat,verify nine H A d v=true

def need (H:List Nat) :=
  if H=[3] then 41 else if H.length=1 then 43 else
  if H=[3,9] ∨ H=[9,3] then 33 else 50-8*H.length

def Approved (S:List Nat) (m:Nat) :=
  ∀h:Nat,m.testBit h=true→Covered false (h::S) (need (h::S))

theorem glue {S:List Nat} {i j:Nat} (a:Approved S i) (b:Approved S j) :
    Approved S (i ||| j):=by
  intro x h
  rw [Nat.testBit_or] at h
  exact (Bool.or_eq_true_iff.mp h).elim (a x) (b x)

theorem empty (S:List Nat) : Approved S 0:=by
  intro x h
  simp at h

theorem one (S:List Nat) (u A d:Nat) (h:verify false (u::S) A d (need (u::S))=true) :
    Approved S (2^u):=by
  intro x m
  have eq:u=x:=by
    simpa [Nat.testBit_two_pow] using m
  subst x
  exact ⟨A,d,h⟩

abbrev Data := Nat×Nat×Nat

def bitmap (L:List Data) := (L.map (fun t=>2^t.1)).foldr Nat.lor 0

def accepted (S:List Nat) (a:Data) :=
  verify false (a.1::S) a.2.2 a.2.1 (need (a.1::S))

theorem group (S:List Nat) (L:List Data) (m:Nat)
    (pass:L.all (accepted S)=true) (eq:bitmap L=m) : Approved S m:=by
  subst m
  induction L with
  | nil=>exact empty S
  | cons a L ih=>
    rw [List.all_cons] at pass
    obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp pass
    exact glue (one S a.1 a.2.2 a.2.1 p) (ih q)

end LP

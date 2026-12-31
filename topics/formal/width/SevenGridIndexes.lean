import SevenGridData
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

def size (h i:Nat) := (7-i)*gSize h*qSize i*2
def Block (h i b:Nat) := b+size h i≤count ∧ ∀n,n<size h i→key (b+n)=unpack h i n

theorem decoder (lo:2≤h) (hi:h≤4) (sum:h+i≤6) : ∃b,Block h i b := by
  have table : (h=2 ∧ i=0) ∨ (h=2 ∧ i=1) ∨ (h=2 ∧ i=2) ∨ (h=2 ∧ i=3) ∨ (h=2 ∧ i=4) ∨ (h=3 ∧ i=0) ∨ (h=3 ∧ i=1) ∨ (h=3 ∧ i=2) ∨ (h=3 ∧ i=3) ∨ (h=4 ∧ i=0) ∨ (h=4 ∧ i=1) ∨ (h=4 ∧ i=2) := by omega
  rcases table with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨0,by decide,?_⟩
    intro n lt
    have lim:n<28:=lt
    unfold key
    rw [ite_eq_left (show 0+n<28 by omega),
      show 0+n=n by omega]
  · refine ⟨28,by decide,?_⟩
    intro n lt
    have lim:n<24:=lt
    unfold key
    rw [ite_eq_right (show ¬28+n<28 by omega),
      ite_eq_left (show 28+n<52 by omega),
      show 28+n-28=n by omega]
  · refine ⟨52,by decide,?_⟩
    intro n lt
    have lim:n<40:=lt
    unfold key
    rw [ite_eq_right (show ¬52+n<28 by omega),
      ite_eq_right (show ¬52+n<52 by omega),
      ite_eq_left (show 52+n<92 by omega),
      show 52+n-52=n by omega]
  · refine ⟨92,by decide,?_⟩
    intro n lt
    have lim:n<64:=lt
    unfold key
    rw [ite_eq_right (show ¬92+n<28 by omega),
      ite_eq_right (show ¬92+n<52 by omega),
      ite_eq_right (show ¬92+n<92 by omega),
      ite_eq_left (show 92+n<156 by omega),
      show 92+n-92=n by omega]
  · refine ⟨156,by decide,?_⟩
    intro n lt
    have lim:n<96:=lt
    unfold key
    rw [ite_eq_right (show ¬156+n<28 by omega),
      ite_eq_right (show ¬156+n<52 by omega),
      ite_eq_right (show ¬156+n<92 by omega),
      ite_eq_right (show ¬156+n<156 by omega),
      ite_eq_left (show 156+n<252 by omega),
      show 156+n-156=n by omega]
  · refine ⟨252,by decide,?_⟩
    intro n lt
    have lim:n<84:=lt
    unfold key
    rw [ite_eq_right (show ¬252+n<28 by omega),
      ite_eq_right (show ¬252+n<52 by omega),
      ite_eq_right (show ¬252+n<92 by omega),
      ite_eq_right (show ¬252+n<156 by omega),
      ite_eq_right (show ¬252+n<252 by omega),
      ite_eq_left (show 252+n<336 by omega),
      show 252+n-252=n by omega]
  · refine ⟨336,by decide,?_⟩
    intro n lt
    have lim:n<72:=lt
    unfold key
    rw [ite_eq_right (show ¬336+n<28 by omega),
      ite_eq_right (show ¬336+n<52 by omega),
      ite_eq_right (show ¬336+n<92 by omega),
      ite_eq_right (show ¬336+n<156 by omega),
      ite_eq_right (show ¬336+n<252 by omega),
      ite_eq_right (show ¬336+n<336 by omega),
      ite_eq_left (show 336+n<408 by omega),
      show 336+n-336=n by omega]
  · refine ⟨408,by decide,?_⟩
    intro n lt
    have lim:n<120:=lt
    unfold key
    rw [ite_eq_right (show ¬408+n<28 by omega),
      ite_eq_right (show ¬408+n<52 by omega),
      ite_eq_right (show ¬408+n<92 by omega),
      ite_eq_right (show ¬408+n<156 by omega),
      ite_eq_right (show ¬408+n<252 by omega),
      ite_eq_right (show ¬408+n<336 by omega),
      ite_eq_right (show ¬408+n<408 by omega),
      ite_eq_left (show 408+n<528 by omega),
      show 408+n-408=n by omega]
  · refine ⟨528,by decide,?_⟩
    intro n lt
    have lim:n<192:=lt
    unfold key
    rw [ite_eq_right (show ¬528+n<28 by omega),
      ite_eq_right (show ¬528+n<52 by omega),
      ite_eq_right (show ¬528+n<92 by omega),
      ite_eq_right (show ¬528+n<156 by omega),
      ite_eq_right (show ¬528+n<252 by omega),
      ite_eq_right (show ¬528+n<336 by omega),
      ite_eq_right (show ¬528+n<408 by omega),
      ite_eq_right (show ¬528+n<528 by omega),
      ite_eq_left (show 528+n<720 by omega),
      show 528+n-528=n by omega]
  · refine ⟨720,by decide,?_⟩
    intro n lt
    have lim:n<196:=lt
    unfold key
    rw [ite_eq_right (show ¬720+n<28 by omega),
      ite_eq_right (show ¬720+n<52 by omega),
      ite_eq_right (show ¬720+n<92 by omega),
      ite_eq_right (show ¬720+n<156 by omega),
      ite_eq_right (show ¬720+n<252 by omega),
      ite_eq_right (show ¬720+n<336 by omega),
      ite_eq_right (show ¬720+n<408 by omega),
      ite_eq_right (show ¬720+n<528 by omega),
      ite_eq_right (show ¬720+n<720 by omega),
      ite_eq_left (show 720+n<916 by omega),
      show 720+n-720=n by omega]
  · refine ⟨916,by decide,?_⟩
    intro n lt
    have lim:n<168:=lt
    unfold key
    rw [ite_eq_right (show ¬916+n<28 by omega),
      ite_eq_right (show ¬916+n<52 by omega),
      ite_eq_right (show ¬916+n<92 by omega),
      ite_eq_right (show ¬916+n<156 by omega),
      ite_eq_right (show ¬916+n<252 by omega),
      ite_eq_right (show ¬916+n<336 by omega),
      ite_eq_right (show ¬916+n<408 by omega),
      ite_eq_right (show ¬916+n<528 by omega),
      ite_eq_right (show ¬916+n<720 by omega),
      ite_eq_right (show ¬916+n<916 by omega),
      ite_eq_left (show 916+n<1084 by omega),
      show 916+n-916=n by omega]
  · refine ⟨1084,by decide,?_⟩
    intro n lt
    have lim:n<280:=lt
    unfold key
    rw [ite_eq_right (show ¬1084+n<28 by omega),
      ite_eq_right (show ¬1084+n<52 by omega),
      ite_eq_right (show ¬1084+n<92 by omega),
      ite_eq_right (show ¬1084+n<156 by omega),
      ite_eq_right (show ¬1084+n<252 by omega),
      ite_eq_right (show ¬1084+n<336 by omega),
      ite_eq_right (show ¬1084+n<408 by omega),
      ite_eq_right (show ¬1084+n<528 by omega),
      ite_eq_right (show ¬1084+n<720 by omega),
      ite_eq_right (show ¬1084+n<916 by omega),
      ite_eq_right (show ¬1084+n<1084 by omega),
      show 1084+n-1084=n by omega]
#print axioms decoder
end Safe.Seven.Mesh

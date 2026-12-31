import GcCrowd
namespace Fixed.Tri
open Ratios Low
variable {m i j x y a b t u n l : Nat} {A D : List Nat}
def row (m i n : Nat) := (ask m i).map (·+n)

theorem apart_row (hi : i<2*m) (n : Nat) : Apart (row m i n) :=
  List.pairwise_map.mpr ((ask_sp hi).imp (by
    intro a b h;unfold Q at h;unfold close;omega))

theorem multiple (q : x∈ask m i) : x%256=0 := by
  simp only [ask,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl|rfl|rfl <;> simp [d,s,h,Q] <;> omega

theorem collision (hi : i<2*m) (hj : j<2*m)
    (e : x∈ask m i) (f : y∈ask m j) (p : a∈ask m i) (q : b∈ask m j)
    (h : close (x+n) (y+l)) (g : close (a+n) (b+l)) (lt : x<a) : i=j := by
  have v := (ask_sp hi).gap e p lt
  have ex:=multiple e;have ey:=multiple f;have ea:=multiple p;have eb:=multiple q
  unfold Q at v
  unfold close at h g
  have by' : y<b := by omega
  have eq : a-x=b-y := by omega
  apply ask_diff hi hj (n:=a-x) (l:=b-y) (x:=x) (y:=y)
    ⟨e,by rwa [show x+(a-x)=a by omega],by omega⟩
    ⟨f,by rwa [show y+(b-y)=b by omega],by omega⟩ <;> omega

theorem oneCross (hi : i<2*m) (hj : j<2*m) (ne : i≠j)
    (e : x∈row m i n) (f : y∈row m j l) (p : a∈row m i n) (q : b∈row m j l)
    (h : close x y) (g : close a b) : x=a ∧ y=b := by
  obtain ⟨z,z1,rfl⟩ := List.mem_map.mp e
  obtain ⟨w,w1,rfl⟩ := List.mem_map.mp f
  obtain ⟨r,r1,rfl⟩ := List.mem_map.mp p
  obtain ⟨v,v1,rfl⟩ := List.mem_map.mp q
  have z2 : z=r := by
    rcases Nat.lt_trichotomy z r with x|x|x
    · exact (ne (collision hi hj z1 w1 r1 v1 h g x)).elim
    · exact x
    exact (ne (collision hi hj r1 v1 z1 w1 g h x)).elim
  subst r
  have a := multiple w1;have b := multiple v1
  unfold close at h g
  omega

theorem select3 (p : Apart A) (n : A.length=4)
    (h : ∀ i∈A,∀ j∈D,∀ x∈A,∀ y∈D,close i j → close x y → i=x) :
    ∃ S : List Nat,S⊆A ∧ Apart S ∧ 3≤S.length ∧ ∀ x∈S,∀ y∈D,¬close x y := by
  by_cases q : ∃ i∈A,∃ j∈D,close i j
  · obtain ⟨i,m,j,t,l⟩:=q
    refine ⟨A.erase i,List.erase_sublist.subset,List.Pairwise.sublist List.erase_sublist p,
      by rw [List.length_erase_of_mem m,n];decide,?_⟩
    intro x v y w g
    exact p.nd.not_mem_erase (h i m j t x (List.mem_of_mem_erase v) y w l g ▸ v : i∈A.erase i)
  exact ⟨A,List.Subset.refl _,p,by omega,fun x u y v g=>q ⟨x,u,y,v,g⟩⟩

end Fixed.Tri

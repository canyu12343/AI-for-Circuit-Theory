import BwCircuit

/- The one-gate jump at equality is attained for arbitrarily large
   coefficient heights, with an odd positive output and a two-bit input. -/
namespace SpacedBits.Sharp
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

def c (m : Nat) : Int := 1-2^(m+1)
def p (m : Nat) : Word := [c m,1]
def M (m : Nat) := 2^(m+1)-1
def lsb := raw 0
def msb := raw 1
def mix := gate xorOp lsb msb
def both := gate (fun a b=>a*b) lsb msb
def larger := flag .pos

variable {m i N j n : Nat} {x : Int} {G : Pool}

theorem howmany (m : Nat) : cut 1 (M m)=m+2 := by
  have u:=Nat.one_le_pow m 2 (by decide)
  have z:M m ≠ 0 := by unfold M;rw [Nat.pow_succ]; omega
  have lo := (Nat.le_log2 (k:=m) z).mpr (by unfold M;rw [Nat.pow_succ]; omega)
  have hi := (Nat.log2_lt (k:=m+1) z).mpr (by unfold M;rw [Nat.pow_succ]; omega)
  unfold cut
  omega

theorem cneg (m : Nat) : c m<0 := by
  unfold c
  rw [pow_cast,Nat.pow_succ]
  have u:=Nat.one_le_pow m 2 (by decide)
  omega

theorem bound (m : Nat) : heightLE [p m] (M m) := by
  intro w hw
  obtain rfl:=List.mem_singleton.mp hw
  intro u hu
  simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
  have v:=Nat.one_le_pow m 2 (by decide)
  unfold M
  rw [Nat.pow_succ]
  rcases hu with rfl|rfl
  · rw [c,pow_cast,Nat.pow_succ]
    omega
  omega

theorem cases_two (t : fits 1 x) : x=0 ∨ x=1 ∨ x= -2 ∨ x= -1 := by
  simp [fits] at t
  omega

theorem larger_floor (t : fits 1 x) (h : 1≤i) : x/2^i = if x<0 then -1 else 0 := by
  apply floor_small
  have h' := up h
  unfold fits at t
  omega

theorem bottom (le : m+2≤N) (less : i<m+1) :
    same 1 (output .idle (p m) N i) (raw i) := by
  intro x _
  rw [p,low .idle [1] (show i<N by omega),Carry.val,Int.add_zero,
    c,Int.sub_mul,Int.one_mul,Int.sub_eq_add_neg,←Int.mul_neg,low_bit less]
  rfl

theorem copies (le : 1≤j) : same 1 (raw j) msb := by
  intro x t
  rw [msb,raw,raw,bit,bit,larger_floor t le,larger_floor t (Nat.le_refl 1)]

theorem middle (le : m+2≤N) :
    same 1 (output .idle (p m) N (m+1)) mix := by
  intro x t
  rw [p,low .idle [1] (show m+1<N by omega),Carry.val,Int.add_zero,
    c,Int.sub_mul,Int.one_mul,Int.sub_eq_add_neg,←Int.mul_neg,
    ←Nat.add_zero (m+1),high_bit,larger_floor t (by omega)]
  rcases cases_two t with rfl|rfl|rfl|rfl <;> decide

theorem top (le : m+2≤N) :
    same 1 (output .idle (p m) N (N+j)) (if j=0 then both else msb) := by
  intro x t
  have ac := bound m (p m) (by simp) (c m) List.mem_cons_self
  have hn : cut 1 (M m) ≤ N := by rwa [howmany]
  have adv : advance .idle (c m)=.pos := by
    rw [advance,ite_eq_right (by have z:=cneg m;omega),ite_eq_left (cneg m)]
  rw [p,high ac t .idle [1] hn,adv,output,eval,eval,Int.mul_zero,Int.add_zero,Int.one_mul]
  by_cases hj : j=0
  · subst j
    rcases cases_two t with rfl|rfl|rfl|rfl <;> decide
  have q:fits 1 (x+Carry.pos.val x) := by
    simp [fits,Carry.val] at *
    split <;> omega
  rw [ite_eq_right hj,bit,larger_floor q (by omega)]
  rcases cases_two t with rfl|rfl|rfl|rfl <;> decide

theorem inserted (gt : m+2<N) :
    same 1 (output .idle (p m) N (m+2)) larger := by
  intro x t
  have ac := bound m (p m) (by simp) (c m) List.mem_cons_self
  have hn : cut 1 (M m) ≤ m+2 := by rw [howmany];exact Nat.le_refl _
  rw [p,low .idle [1] gt,bit_sign ac t .idle hn,advance,
    ite_eq_right (by have z:=cneg m;omega),ite_eq_left (cneg m)]
  rfl


def ready : Pool := both::mix::base 1

theorem prepared : Network 1 allLut 2 ready := by
  have a:lsb∈base 1 := raw_input (by decide)
  have b:msb∈base 1 := raw_input (by decide)
  have g:Network 1 allLut 1 (mix::base 1) := .step .start a b trivial
  exact .step g (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b) trivial

theorem short (m : Nat) : costLE 1 allLut [p m] (m+2) 2 := by
  refine ⟨2,ready,Nat.le_refl _,prepared,?_⟩
  intro w hw i
  obtain rfl:=List.mem_singleton.mp hw
  have a:msb∈ready := prepared.inputs (raw_input (by decide))
  have b:lsb∈ready := prepared.inputs (raw_input (by decide))
  by_cases lt : i<m+1
  · have e:=bottom (Nat.le_refl _) lt
    by_cases z : i=0
    · subst i;exact ⟨_,b,e⟩
    exact ⟨_,a,fun x t=>(e x t).trans (copies (by omega) x t)⟩
  by_cases eq : i=m+1
  · subst i
    exact ⟨mix,List.mem_cons_of_mem _ List.mem_cons_self,middle (Nat.le_refl _)⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show m+2≤i by omega)
  refine ⟨_,?_,top (j:=j) (Nat.le_refl _)⟩
  split
  · exact List.mem_cons_self
  exact a

def tag (f : Wire) : Int := f 0+2*f 1+4*f (-2)+8*f (-1)

theorem tag_congr {f g : Wire} (e : same 1 f g) : tag f=tag g := by
  rw [tag,tag,e 0 (by unfold fits; decide),e 1 (by unfold fits; decide),e (-2) (by unfold fits; decide),e (-1) (by unfold fits; decide)]

theorem require_tag {f : Wire} (done : meets 1 G [p m] N)
    (e : same 1 (output .idle (p m) N i) f) : tag f∈G.map tag := by
  obtain ⟨z,hz,h⟩:=done _ (List.mem_singleton.mpr rfl) i
  exact List.mem_map.mpr ⟨z,hz,(tag_congr h).symm.trans (tag_congr e)⟩

theorem length {lib : Lib} (net : Network 1 lib n G) : G.length=4+n := by
  induction net with
  | start => rfl
  | step _ _ _ _ ih => rw [List.length_cons,ih];omega

theorem prices (le : m+2≤N) (net : Network 1 allLut n G) (done : meets 1 G [p m] N) :
    2≤n ∧ (m+2<N → 3≤n) := by
  have a : [0,15,10,12]⊆G.map tag := List.map_subset tag net.inputs
  have b : (6:Int)∈G.map tag := require_tag done (middle le)
  have c' : (8:Int)∈G.map tag := require_tag done (top (j:=0) le)
  have u : [8,6,0,15,10,12]⊆G.map tag :=
    List.cons_subset.mpr ⟨c',List.cons_subset.mpr ⟨b,a⟩⟩
  constructor
  · have h:=List.Nodup.length_le_of_subset (by decide) u
    rw [List.length_map,length net] at h
    exact Nat.le_of_add_le_add_left (a:=4) h
  intro gt
  have z : (2:Int)∈G.map tag := require_tag done (inserted gt)
  have v : [2,8,6,0,15,10,12]⊆G.map tag := List.cons_subset.mpr ⟨z,u⟩
  have h:=List.Nodup.length_le_of_subset (by decide) v
  rw [List.length_map,length net] at h
  exact Nat.le_of_add_le_add_left (a:=4) h

theorem sharp (m N : Nat) (gt : m+2<N) :
    cut 1 (M m)=m+2 ∧ heightLE [p m] (M m) ∧
    costLE 1 allLut [p m] (m+2) 2 ∧ ¬costLE 1 allLut [p m] (m+2) 1 ∧
    costLE 1 allLut [p m] N 3 ∧ ¬costLE 1 allLut [p m] N 2 := by
  have t:=howmany m
  refine ⟨t,bound m,short m,?_,at_most_one (bound m) (by omega) (by omega) trivial (short m),?_⟩
  · rintro ⟨n,G,le,net,done⟩
    have h:=(prices (Nat.le_refl _) net done).1
    omega
  rintro ⟨n,G,le,net,done⟩
  have h:=(prices (by omega) net done).2 gt
  omega

#print axioms sharp
end SpacedBits.Sharp

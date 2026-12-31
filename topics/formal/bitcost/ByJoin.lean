import ByBlock
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {A B:Int}

theorem parents (cl:Legal l) (m:c∈l) :
    c.x∈1::labels l ∧ c.y∈1::labels l ∧ c.z∈1::labels l:=by
  have out:c.z∈1::labels l:=List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,m,rfl⟩)
  suffices c.x∈1::labels l ∧ c.y∈1::labels l from ⟨this.1,this.2,out⟩
  clear out
  induction cl with
  | base=>exact (List.not_mem_nil m).elim
  | @step d q _ x y _ ih=>
    have sub:1::labels q⊆1::labels (d::q):=by
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨sub x,sub y⟩
    exact ⟨sub (ih h).1,sub (ih h).2⟩

theorem legal_join (low:Legal l) (seed:helper∈l) (top:Legal (g++[helper])) :
    Legal (g++l):=by
  induction g with
  | nil=>exact low
  | cons c g ih=>
    have sub:1::labels (g++[helper])⊆1::labels (g++l):=by
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      obtain ⟨d,h,rfl⟩:=List.mem_map.mp m
      apply List.mem_cons_of_mem
      refine List.mem_map.mpr ⟨d,?_,rfl⟩
      rcases List.mem_append.mp h with u|u
      · exact List.mem_append_left _ u
      exact List.mem_append_right _ ((List.mem_singleton.mp u).symm ▸ seed)
    rw [List.cons_append] at top
    cases top with
    | step old x y ok=>exact .step (ih old) (sub x) (sub y) ok

theorem Levels.copy {s':Int→Nat} (cl:Legal l) (lv:Levels l s D)
    (eq:∀x∈1::labels l,s' x=s x) : Levels l s' D:=by
  intro c m
  obtain ⟨x,y,z⟩:=parents cl m
  rw [eq _ x,eq _ y,eq _ z]
  exact lv c m

theorem stages_join (ha:6≤a) (lo:Piece a k n w D A l)
    (top:Piece (a+2*k) j n w D B (g++[helper])) :
    ∃s:Int→Nat,s 1=0 ∧ s 3=1 ∧ Levels (g++l) s D:=by
  obtain ⟨p,p1,p3,lp⟩:=lo.levels
  obtain ⟨q,q1,q3,lq⟩:=top.levels
  let z:=fun v:Int=>if span v<a+2*k then p v else q v
  have s1:z 1=0:=by unfold z;rw [p1,q1];split <;> rfl
  have s3:z 3=1:=by unfold z;rw [p3,q3];split <;> rfl
  have low:Levels l z D:=by
    refine lp.copy lo.legal ?_
    intro v m
    rcases lo.bounds ha m with rfl|rfl|h
    · exact s1.trans p1.symm
    · exact s3.trans p3.symm
    exact ite_eq_left h.2
  have high:Levels (g++[helper]) z D:=by
    refine lq.copy top.legal ?_
    intro v m
    rcases top.bounds (by omega) m with rfl|rfl|h
    · exact s1.trans q1.symm
    · exact s3.trans q3.symm
    exact ite_eq_right (by omega)
  refine ⟨z,s1,s3,?_⟩
  intro c m
  rcases List.mem_append.mp m with m|m
  · exact high _ (List.mem_append_left _ m)
  exact low _ m

theorem join_piece (ha:6≤a) (two:2≤n) (lo:Piece a k n w D A l)
    (top:Piece (a+2*k) j n w D B (g++[helper])) :
    Piece a (k+j) n w D (A+B) (g++l):=by
  have st:∀c∈g,c∈g++[helper]:=fun _ m=>List.mem_append_left _ m
  have lt:=top.len
  simp only [List.length_append,List.length_cons,List.length_nil] at lt
  refine ⟨legal_join lo.legal lo.seed top.legal,?_,?_,List.mem_append_right _ lo.seed,
    ?_,?_,?_,stages_join ha lo top⟩
  · intro c m
    rcases List.mem_append.mp m with m|m
    · exact top.fit _ (st _ m)
    exact lo.fit _ m
  · rw [List.length_append,lo.len];omega
  · intro i h
    rw [labels,List.map_append]
    by_cases small:i<k
    · exact List.mem_append_right _ (lo.covers i small)
    have m:=top.covers (i-k) (by omega)
    rw [show a+2*k+2*(i-k)=a+2*i by omega,labels,List.map_append] at m
    rcases List.mem_append.mp m with m|m
    · exact List.mem_append_left _ m
    have e:M (a+2*i)=3:=List.mem_singleton.mp m
    have:=M_eq3 e;omega
  · intro c m
    rcases List.mem_append.mp m with m|m
    · exact top.left _ (st _ m)
    exact lo.left _ m
  have bill:=top.charge
  rw [sum_cat,total_cons,seed_free two] at bill
  rw [sum_cat,lo.charge]
  have e:total (delta n) []=0:=rfl
  omega

theorem join_block (ha:6≤a) (two:2≤n) (lo:Piece a k n w D A l)
    (top:Piece (a+2*k) j n w D B (block (a+2*k) j)) :
    Piece a (k+j) n w D (A+B) (trim (block (a+2*k) j)++l):=by
  apply join_piece ha two lo
  rw [←last_seed]
  exact top

#print axioms join_block
end WordBits.Frontier

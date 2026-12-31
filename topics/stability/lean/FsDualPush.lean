import FsDualOps

/- Transpose a reverse live computation. Keep several outstanding uses
   of a gate separate until the gate is actually expanded. -/
namespace FiniteShift.Transpose
open Order122
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def eval : Terms → Value
  | [] => 0
  | t::Z => add (mul t.1 t.2) (eval Z)

def Tagged (C : Labels) (Z : Terms) : Prop :=
  ∀ a∈Z,Atom C a.2

def spare (Z : Terms) (x : Value) : Terms := Z.filter (fun t=>t.1≠x)

def Supplied (E C : Labels) (Z : Terms) : Prop :=
  ∀ a∈Z,a.1∈C ∧ Atom E a.2

variable {C D E : Labels} {x y t : Value} {n : Nat} {Z : Terms}

theorem add_swap (a b c : Value) : add a (add b c)=add b (add a c) := by
  rw [←add_assoc,←add_assoc,add_comm a]

theorem spare_map (Z : Terms) (x : Value) :
    (spare Z x).map Prod.fst=(Z.map Prod.fst).filter (fun y=>y≠x) := by
  unfold spare
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    by_cases e:a.1=x <;> simp [e] <;> simpa using ih

theorem spared (h : x∉Z.map Prod.fst) : spare Z x=Z := by
  unfold spare
  apply List.filter_eq_self.mpr
  intro t m
  exact decide_eq_true fun e=>h (List.mem_map.mpr ⟨t,m,e⟩)

/-- Combine the outstanding uses of x. If there are a of them this adds
    exactly a-1 coefficient instructions. -/
theorem collect (b : Built C) (h : Tagged C Z) (m : x∈Z.map Prod.fst) :
    ∃ D z, Built D ∧ C⊆D ∧ Atom D z ∧
      (spare Z x).length+D.length+1=Z.length+C.length ∧
      eval Z=add (mul x z) (eval (spare Z x)) := by
  induction Z with
  | nil => simp at m
  | cons a Z ih =>
    have tail : Tagged C Z := fun t mt=>h _ (List.mem_cons_of_mem _ mt)
    by_cases e:a.1=x
    · have drop : spare (a::Z) x=spare Z x := by simp [spare,e]
      by_cases k:x∈Z.map Prod.fst
      · obtain ⟨D,z,d,sub,az,len,g⟩:=ih tail k
        have w:=(h a List.mem_cons_self).extend sub
        obtain ⟨u,i,j⟩:=merge_pair w az
        refine ⟨u::D,add a.2 z,.push d i,List.subset_cons_of_subset _ sub,j,?_,?_⟩
        · rw [drop,List.length_cons,List.length_cons];omega
        rw [drop,eval,e,g,mul_add,add_assoc]
      refine ⟨C,a.2,b,List.Subset.refl _,h _ List.mem_cons_self,?_,?_⟩
      · rw [drop,spared k,List.length_cons];omega
      rw [drop,spared k,eval,e]
    have keep : spare (a::Z) x=a::spare Z x := by simp [spare,e]
    have k:x∈Z.map Prod.fst := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    obtain ⟨D,z,d,sub,az,len,g⟩:=ih tail k
    refine ⟨D,z,d,sub,az,?_,?_⟩
    · rw [keep,List.length_cons,List.length_cons];omega
    rw [keep,eval,g,eval,add_swap]

theorem switch_terms (h : Tagged C Z) (env : ∀ x∈Z.map Prod.fst,x∈E) :
    ∃ W, Supplied E C W ∧ W.length=Z.length ∧ eval W=eval Z := by
  induction Z with
  | nil => exact ⟨[],by simp [Supplied],rfl,rfl⟩
  | cons a Z ih =>
    obtain ⟨W,d,l,g⟩:=ih (fun t m=>h _ (List.mem_cons_of_mem _ m))
      (fun y m=>env _ (List.mem_cons_of_mem _ m))
    obtain ⟨c,m,i,e⟩:=h _ List.mem_cons_self
    have v:=Atom.base (env _ List.mem_cons_self)
    refine ⟨(c,rot i a.1)::W,?_,by simp [l],?_⟩
    · intro t mt
      rcases List.mem_cons.mp mt with rfl|u
      · exact ⟨m,v.rotate i⟩
      exact d _ u
    rw [eval,eval,g,e]
    change add (mul c (rot i a.1)) _=_
    rw [←rot_mul,mul_comm (rot i c)]

theorem transpose (b : Built C) (h : Tagged C Z)
    (d : Back E n (Z.map Prod.fst)) (two : 2≤Z.length ∨ 0<n) :
    ∃ D W, Built D ∧ Supplied E D W ∧ 2≤W.length ∧
      D.length+W.length=C.length+Z.length+n ∧ eval W=eval Z := by
  induction n generalizing C Z with
  | zero =>
    rw [Back] at d
    obtain ⟨W,q,l,e⟩:=switch_terms h d
    exact ⟨C,W,b,q,by omega,by omega,e⟩
  | succ n ih =>
    rw [Back] at d
    obtain ⟨u,v,i,j,m,p⟩:=d
    let x:=step i j u v
    obtain ⟨D,z,f,sub,a,l,g⟩:=collect (x:=x) b h m
    let P:Terms := (u,rot i z)::(v,rot j z)::spare Z x
    have w : Tagged D P := by
      intro s ms
      rcases List.mem_cons.mp ms with rfl|ms
      · exact a.rotate i
      rcases List.mem_cons.mp ms with rfl|ms
      · exact a.rotate j
      exact (h s (List.mem_filter.mp ms).1).extend sub
    have e : Back E n (P.map Prod.fst) := by
      simp only [P,List.map_cons,spare_map]
      exact p
    have eq : eval P=eval Z := by
      change add (mul u (rot i z)) (add (mul v (rot j z)) (eval (spare Z x)))=eval Z
      rw [g,←add_assoc]
      unfold x
      rw [step_expand]
    obtain ⟨D',W,f',d',w',len,y⟩:=ih f w e (.inl (by simp [P]))
    refine ⟨D',W,f',d',w',?_,y.trans eq⟩
    simp only [P,List.length_cons] at len
    omega

#print axioms collect
#print axioms transpose
end FiniteShift.Transpose

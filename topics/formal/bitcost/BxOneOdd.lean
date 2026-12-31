import BxOnePair
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

/-- Target indices that can share a gate with an odd-index auxiliary. -/
def Near (b i:Nat) : Prop := i+1=b ∨ b+1=i ∨ 2*b=i

theorem index_node (ha:6≤a) (m:InPool a z) :
    ∃i:Nat,1≤i ∧ z=M i ∧ (i=1 ∨ InBand a i):=by
  rcases m with m|⟨i,h,e⟩
  · exact ⟨1,by decide,m,.inl rfl⟩
  exact ⟨i,by have:=h.1;omega,e,.inr h⟩

theorem odd_forced (h:Clean a n w (M b) (c::l)) (hb:3≤b) (ob:b%2=1)
    (hi:InBand a i) (out:c.z=M i) (away:¬Near b i) : c=direct i:=by
  obtain ⟨g,hx,hy,fresh⟩:=h.step
  have lg:=h.high
  have ii:1≤i:=by have:=hi.1;omega
  have parent:∀{z},z∈1::labels l→∃j,1≤j ∧ z=M j ∧ (j=b ∨ j=1 ∨ InBand a j):=by
    intro z m
    by_cases ez:z=M b
    · exact ⟨b,by omega,ez,.inl rfl⟩
    obtain ⟨j,p,e,ok⟩:=index_node lg (h.tail.node m ez)
    exact ⟨j,p,e,.inr ok⟩
  obtain ⟨j,pj,ej,hj⟩:=parent hx
  obtain ⟨k,pk,ek,hk⟩:=parent hy
  have eq:=gate_rule g.ok pj pk ii ej ek out
  have no:j≠b ∧ k≠b:=by
    unfold InBand at hi hj hk
    unfold Near at away
    unfold Rule at eq
    omega
  have nx:c.x≠M b:=fun e=>no.1 (M_inj (ej.symm.trans e))
  have ny:c.y≠M b:=fun e=>no.2 (M_inj (ek.symm.trans e))
  exact forced (by omega) hi (h.tail.node hx nx) (h.tail.node hy ny)
    (fun e=>fresh (e.symm ▸ hx)) g.ok out

theorem odd_gen (h:Clean a n w (M b) (c::l)) (hb:3≤b) (ob:b%2=1)
    (out:c.z=M b) : c=direct b ∨ ∃i,InBand a i ∧ Near b i ∧ M i∈labels l:=by
  obtain ⟨g,hx,hy,fresh⟩:=h.step
  have lg:=h.high
  have na:M b∉labels l:=fun m=>fresh (List.mem_cons_of_mem _ (out.symm ▸ m))
  obtain ⟨j,pj,ej,hj⟩:=index_node lg (h.tail.rooted na hx)
  obtain ⟨k,pk,ek,hk⟩:=index_node lg (h.tail.rooted na hy)
  have eq:=gate_rule g.ok pj pk (by omega) ej ek out
  have cases3:(j=1 ∧ k=1) ∨ (InBand a j ∧ Near b j) ∨ (InBand a k ∧ Near b k):=by
    unfold Rule at eq
    unfold InBand at hj hk ⊢
    unfold Near
    omega
  rcases cases3 with ⟨rfl,rfl⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · left
    have big:1<c.z:=by have:=large (show 2≤b by omega);omega
    rcases roots_case g big ej ek with e|pl|⟨_,d⟩
    · have:=M_eq3 (out.symm.trans e);omega
    · exact (pl.noM (by omega) out).elim
    have p:M b=M c.p:=out.symm.trans (congrArg Cell.z d)
    exact d.trans (congrArg direct (M_inj p).symm)
  · right
    refine ⟨j,h1,h2,?_⟩
    rcases List.mem_cons.mp hx with e|m
    · have:=M_eq1 (ej.symm.trans e);have:=h1.1;omega
    exact ej ▸ m
  right
  refine ⟨k,h1,h2,?_⟩
  rcases List.mem_cons.mp hy with e|m
  · have:=M_eq1 (ek.symm.trans e);have:=h1.1;omega
  exact ek ▸ m

theorem no_aux_paid (h:Clean a n w u l) (na:u∉labels l) (hi:InBand a i)
    (m:M i∈labels l) : Paid n l (M i) a:=by
  obtain ⟨c,t,g,sub,e⟩:=h.at_label m
  obtain ⟨pc,hx,hy,fresh⟩:=g.step
  have nt:u∉labels t:=by
    intro p
    obtain ⟨d,b,z⟩:=List.mem_map.mp p
    exact na (List.mem_map.mpr ⟨d,sub (List.mem_cons_of_mem _ b),z⟩)
  have lg:=h.high
  have f:=forced (by omega) hi (g.tail.rooted nt hx) (g.tail.rooted nt hy)
    (fun e=>fresh (e.symm ▸ hx)) pc.ok e
  refine ⟨c,sub List.mem_cons_self,e,?_⟩
  have:=hi.1
  rw [f,direct_delta h.two (by omega)];omega

theorem odd_first (h:Clean a n w (M b) l) (hb:3≤b) (ob:b%2=1)
    (wide:a≤b+1) (m:M b∈labels l) :
    ∃j,(j=b ∨ Near b j) ∧ Paid n l (M j) (a-1:Int):=by
  obtain ⟨c,t,g,sub,e⟩:=h.at_label m
  rcases odd_gen g hb ob e with d|⟨i,hi,near,mi⟩
  · exact ⟨b,.inl rfl,c,sub List.mem_cons_self,e,by rw [d,direct_delta h.two (by omega)];omega⟩
  have nt:M b∉labels t:=fun x=>g.step.2.2.2 (List.mem_cons_of_mem _ (e.symm ▸ x))
  refine ⟨i,.inr near,?_⟩
  exact (no_aux_paid g.tail nt hi mi).weaken (fun _ r=>sub (List.mem_cons_of_mem _ r)) (by omega)

theorem odd_other (h:Clean a n w (M b) l) (hb:3≤b) (ob:b%2=1)
    (hi:InBand a i) (mi:M i∈labels l) (away:¬Near b i) :
    Paid n l (M i) a:=by
  obtain ⟨c,t,g,sub,e⟩:=h.at_label mi
  refine ⟨c,sub List.mem_cons_self,e,?_⟩
  have:=h.high;have:=hi.1
  rw [odd_forced g hb ob hi e away,direct_delta h.two (by omega)];omega

#print axioms odd_first
#print axioms odd_other

end WordBits.One

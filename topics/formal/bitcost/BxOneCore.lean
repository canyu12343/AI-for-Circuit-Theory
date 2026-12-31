import BxDebt
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

/-- Prefix of a duplicate-free network having at most one exceptional label u. -/
structure Clean (a n w:Nat) (u:Int) (l:Net) : Prop where
  high:6≤a
  hn:w≤n
  two:2≤n
  legal:Legal l
  fit:Fits l w
  nd:(1::labels l).Nodup
  pool:∀{z},z∈labels l→z≠u→∃i,InBand a i ∧ z=M i

theorem Clean.tail (h:Clean a n w u (c::l)) : Clean a n w u l:=by
  obtain ⟨e,d⟩:=List.nodup_cons.mp h.nd
  have old:Legal l:=by cases h.legal;assumption
  exact ⟨h.high,h.hn,h.two,old,h.fit.tail,
    List.nodup_cons.mpr ⟨fun f=>e (List.mem_cons_of_mem _ f),(List.nodup_cons.mp d).2⟩,
    fun m=>h.pool (List.mem_cons_of_mem _ m)⟩

theorem Clean.step (h:Clean a n w u (c::l)) : Proper n w c ∧
    c.x∈1::labels l ∧ c.y∈1::labels l ∧ c.z∉1::labels l:=by
  have g:=h.legal.proper h.two h.hn h.fit (c:=c) List.mem_cons_self
  cases h.legal with
  | step _ x y _=>
    refine ⟨g,x,y,?_⟩
    obtain ⟨e,d⟩:=List.nodup_cons.mp h.nd
    intro f
    rcases List.mem_cons.mp f with f|f
    · exact e (List.mem_cons.mpr (.inl f.symm))
    exact (List.nodup_cons.mp d).1 f

theorem Clean.node (h:Clean a n w u l) (mem:z∈1::labels l) (ne:z≠u) :
    InPool a z:=(List.mem_cons.mp mem).imp_right (fun e=>h.pool e ne)

theorem Clean.notone (h:Clean a n w u l) (mem:z∈labels l) : z≠1:=
  fun e=>(List.nodup_cons.mp h.nd).1 (e ▸ mem)

theorem Clean.rooted (h:Clean a n w u l) (m:u∉labels l) (mem:z∈1::labels l) :
    InPool a z:=(List.mem_cons.mp mem).imp_right (fun e=>h.pool e (fun f=>m (f ▸ e)))

theorem single_aux (v:Valid a k) (ha:6≤a) (hn:w≤n) (two:2≤n)
    (ok:Solves l (targets a k)) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (len:l.length=k+1) : ∃u,Clean a n w u l:=by
  have extra:∃u,u∈labels l ∧ u∉targets a k:=by
    by_cases e:labels l⊆targets a k
    · have h:=(List.nodup_cons.mp nd).2.length_le_of_subset e
      rw [labels,List.length_map,count] at h
      omega
    exact Classical.byContradiction fun b=>e (fun x m=>Classical.byContradiction fun f=>b ⟨x,m,f⟩)
  obtain ⟨u,m,ext⟩:=extra
  refine ⟨u,ha,hn,two,ok.1,fit,nd,?_⟩
  intro z mz ne
  apply v.band
  by_cases bz:z∈targets a k
  · exact bz
  have n2:(z::u::targets a k).Nodup:=by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun h=>h.elim ne bz,ext,nodup a k⟩
  have sub:z::u::targets a k⊆labels l:=by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|f
    · exact mz
    rcases List.mem_cons.mp f with rfl|f
    · exact m
    exact covered v ok f
  have h:=n2.length_le_of_subset sub
  rw [List.length_cons,List.length_cons,count,labels,List.length_map] at h
  omega

theorem M_inj (e:M i=M j) : i=j:=exclusive (whole i) (e ▸ whole j)
theorem M_eq3 (e:M i=3) : i=2:=M_inj (j:=2) e
theorem M_eq1 (e:M i=1) : i=1:=M_inj (j:=1) e
theorem direct_delta (h:2≤n) (hi:2≤i) : delta n (direct i)=i:=by
  rw [delta,(exact_prices h hi).1];omega

/-- z+1 has at least e trailing zeroes. -/
def Trace (z:Int) (e:Nat) : Prop := ∃t:Int,z+1=2^e*t

theorem Trace.full (i:Nat) : Trace (M i) i:=⟨1,by rw [M];omega⟩

theorem Trace.one (oz:z%2=1) : Trace z 1:=by
  exact ⟨z/2+1,by omega⟩

theorem Trace.drop (d:Trace z i) (le:j≤i) : Trace z j:=by
  obtain ⟨t,ht⟩:=d
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
  exact ⟨2^k*t,by rw [ht,Int.pow_add,Int.mul_assoc]⟩

theorem Trace.bound (d:Trace z i) (h:Pick j z) : i≤j:=by
  by_cases le:i≤j
  · exact le
  obtain ⟨t,ht⟩:=d.drop (show j+1≤i by omega)
  obtain ⟨q,oddq,eq⟩:=h
  rw [Int.pow_succ,Int.mul_assoc,eq] at ht
  have := (Int.mul_eq_mul_left_iff (Int.ne_of_gt (pos j))).mp ht
  omega

theorem Trace.size (d:Trace z i) (hi:1≤z) : 2^i≤z+1:=by
  obtain ⟨t,ht⟩:=d
  have lt:0<t:=by
    by_cases t0:t≤0
    · have:=Int.mul_le_mul_of_nonneg_left t0 (Int.le_of_lt (pos i))
      omega
    omega
  have:=Int.mul_le_mul_of_nonneg_left (show 1≤t by omega) (Int.le_of_lt (pos i))
  omega

theorem Trace.tall (d:Trace z i) (g:Good w z) (big:1<z) :
    i≤span z ∧ (i=span z → z=M i):=by
  have h:=d.size g.1
  have h2:=(g.range big).2.1
  have le:i≤span z:=by
    by_cases hi:span z<i
    · have:=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) hi;omega
    omega
  exact ⟨le,fun e=>by rw [e] at h ⊢;unfold M;omega⟩

theorem Trace.pass (d:Trace c.z i) (g:Proper n w c) (hi:0<i) (le:i≤gain n c) :
    Trace c.y i:=by
  obtain ⟨q,hq⟩:=d
  obtain ⟨t,ht⟩:=g.pass (by omega)
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le le
  rw [hk,Int.pow_add,Int.mul_assoc] at ht
  exact ⟨q-2^k*t,by rw [Int.mul_sub];omega⟩

theorem Pick_pass (h:Pick i c.z) (g:Proper n w c) (lt:i<gain n c) : Pick i c.y:=by
  obtain ⟨q,oq,hq⟩:=h
  obtain ⟨t,ht⟩:=g.pass (by omega)
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show i+1≤gain n c by omega)
  rw [hk,Int.pow_add,Int.pow_succ,Int.mul_assoc,Int.mul_assoc] at ht
  exact ⟨q-2*(2^k*t),by omega,by rw [Int.mul_sub];omega⟩

#print axioms single_aux
#print axioms Trace.pass

end WordBits.One

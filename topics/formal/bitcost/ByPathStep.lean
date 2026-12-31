import ByDepth
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

def More (n b:Nat) (c:Cell) : Int := delta n c + if c.z=M (2*b) then b else 0

theorem basic (n b:Nat) (c:Cell) : delta n c≤More n b c:=by unfold More;omega

theorem on_path (cl:Clean a n w (M b) l) (low:b<a) :
    ∀c∈l,0≤delta n c:=by
  apply cl.nonneg
  intro i hi pick
  have:=exclusive pick (whole b)
  have:=hi.1;omega

/-- The rise in exponent cannot exceed the signed incremental cost. -/
theorem rise (g:Proper n w c) (hi:4≤i) (ei:i%2=0) (out:c.z=M i)
    (hj:2≤j) (ej:j%2=0) (low:j<i) (y:c.y=M j) :
    (i:Int)≤(j:Int)+delta n c:=by
  by_cases pg:0<gain n c
  · have regular:¬OddAux c.y:=by
      rintro ⟨l,_,ol,z⟩
      have:=M_inj (z.symm.trans y);omega
    have:=regular_price g hi ei out pg regular
    by_cases bad:j<gain n c
    · have tr:Trace c.z i:=out.symm ▸ Trace.full i
      have t:=(tr.drop (show j+1≤i by omega)).pass g (by omega) (by omega)
      rw [y] at t
      have:=t.bound (whole j)
      omega
    omega
  have f:=g.low
  rw [out,span_M (by omega)] at f;omega

def Levels (l:Net) (s:Int→Nat) (D:Nat) : Prop :=
  ∀c∈l,max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤D

def Step (a b i n:Nat) (c:Cell) (l:Net) (s:Int→Nat) : Prop :=
  (i:Int)≤More n b c ∨
  ∃j,InBand a j ∧ M j∈labels l ∧ s (M j)+1≤s (M i) ∧
    (i=j+b ∨ j=i+b) ∧ (i:Int)≤(j:Int)+More n b c

theorem contact (cl:Clean a n w (M b) (c::l)) (hb:2≤b) (eb:b%2=0) (low:b<a)
    (hi:InBand a i) (out:c.z=M i) (dep:max (s c.x) (s c.y)+1≤s c.z)
    (pair:(c.x=M b ∧ c.y=x) ∨ (c.y=M b ∧ c.x=x)) (ne:x≠M b) :
    Step a b i n c l s:=by
  obtain ⟨g,mx,my,fresh⟩:=cl.step
  have px:x∈1::labels l:=by
    rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
  obtain ⟨j,pj,ej,hj⟩:=index_node cl.high (cl.tail.node px ne)
  have ai:=hi.1;have ei:=hi.2.2
  have shape:i=j+b ∨ j=i+b:=by
    rcases pair with ⟨h,rfl⟩|⟨h,rfl⟩
    · have r:=gate_rule g.ok (by omega) pj (by omega) h ej out
      unfold Rule at r
      unfold InBand at hj;omega
    have r:=gate_rule g.ok pj (by omega) (by omega) ej h out
    unfold Rule at r
    unfold InBand at hj;omega
  have band:InBand a j:=hj.resolve_left (by omega)
  have aj:=band.1;have oj:=band.2.2
  have large:=cl.high
  have mem:M j∈labels l:=by
    rcases List.mem_cons.mp px with h|h
    · have:=M_eq1 (ej.symm.trans h);omega
    exact ej ▸ h
  have lev:s (M j)+1≤s (M i):=by
    rw [out] at dep
    rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rw [ej] at dep <;> omega
  refine .inr ⟨j,band,mem,lev,shape,?_⟩
  have:=basic n b c
  by_cases up:j<i
  · rcases pair with ⟨_,rfl⟩|⟨h,_⟩
    · have:=rise g (by omega) ei out (by omega) oj up ej;omega
    have:=rise g (by omega) ei out hb eb (by omega) h;omega
  have:=on_path cl low c List.mem_cons_self;omega

theorem move (cl:Clean a n w (M b) (c::l)) (hb:2≤b) (eb:b%2=0) (low:b<a)
    (hi:InBand a i) (out:c.z=M i) (dep:max (s c.x) (s c.y)+1≤s c.z) :
    Step a b i n c l s:=by
  obtain ⟨g,mx,my,fresh⟩:=cl.step
  have:=hi.1;have:=cl.high
  by_cases x:c.x=M b
  · by_cases y:c.y=M b
    · have r:=gate_rule g.ok (by omega) (by omega) (by omega) x y out
      have eq:i=2*b:=by unfold Rule at r;omega
      have:=rise g (by omega) hi.2.2 out hb eb (by omega) y
      left
      rw [More,ite_eq_left (show c.z=M (2*b) by rw [out,eq])]
      omega
    exact contact cl hb eb low hi out dep (.inl ⟨x,rfl⟩) y
  by_cases y:c.y=M b
  · exact contact cl hb eb low hi out dep (.inr ⟨y,rfl⟩) x
  have dir:=forced (by omega) hi (cl.tail.node mx x) (cl.tail.node my y)
    (fun e=>fresh (e.symm ▸ mx)) g.ok out
  have p:delta n c=i:=by rw [dir,direct_delta g.two (by omega)]
  left;have:=basic n b c;omega

#print axioms move
end WordBits.Frontier

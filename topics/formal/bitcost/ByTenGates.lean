import ByTenCharge
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

/-- A rise and a fall for a step of any positive even size.
    In the final witness we only need steps two and four. -/
def climb (i d:Nat) : Cell:=⟨M d,M i,i,0,.plus,M (i+d)⟩
def drop (i d:Nat) : Cell:=⟨M d,M (i+d),i,0,.minusL,M i⟩

def Ready (l:Net) (c:Cell):Prop := c.ok ∧ c.x∈1::labels l ∧ c.y∈1::labels l

theorem M_good (h:2≤i) (lim:i≤w) : Good w (M i):=by
  exact ⟨by have:=WordBits.large h;omega,odd (by omega),by have:=up lim;unfold M;omega⟩

theorem cost_steps (hi:2≤i) (hd:2≤d) (lim:i+d≤w) (hn:w≤n) :
    (climb i d).ok ∧ (drop i d).ok ∧ Fits [climb i d,drop i d] w ∧
    delta n (climb i d)=d ∧ delta n (drop i d)=0:=by
  have ci:=M_good hi (w:=w) (by omega)
  have cd:=M_good hd (w:=w) (by omega)
  have cs:=M_good (by omega) lim
  have val:=join i d
  have rose:(climb i d).ok:=by
    refine ⟨.inl ⟨by change 0<i;omega,rfl⟩,cs.1,cs.2.1,?_⟩
    simp only [climb,Op.apply,Int.pow_zero,Int.one_mul];omega
  have fell:(drop i d).ok:=by
    refine ⟨.inl ⟨by change 0<i;omega,rfl⟩,ci.1,ci.2.1,?_⟩
    simp only [drop,Op.apply,Int.pow_zero,Int.one_mul];omega
  have fit:Fits [climb i d,drop i d] w:=by
    intro c mem
    have:=cs.2.2;have:=ci.1;have:=ci.2.2
    have:=up (show w≤w+1 by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;>
      simp only [climb,drop,Int.pow_zero,Int.one_mul] <;> omega
  have two:2≤n:=by omega
  have gu:Proper n w (climb i d):=⟨hn,two,cd,ci,cs,rose,by change i≤w;omega⟩
  have gd:Proper n w (drop i d):=⟨hn,two,cd,cs,ci,fell,by change i≤w;omega⟩
  have iu:=ci.exact hn two;rw [span_M hi] at iu
  have du:=cd.exact hn two;rw [span_M hd] at du
  have su:=cs.exact hn two;rw [span_M (by omega)] at su
  have upc:carry n (climb i d)=0:=by
    simp only [carry,climb,iu,du,su];split <;> omega
  have dnc:carry n (drop i d)=0:=by
    simp only [carry,drop,iu,du,su];split <;> omega
  refine ⟨rose,fell,fit,?_,?_⟩
  · rw [gu.balance,upc,gu.gain_plus rfl]
    simp only [climb,span_M (show 2≤i+d by omega)];omega
  rw [gd.balance,dnc]
  have gain0:gain n (drop i d)=i:=rfl
  rw [gain0];simp only [drop,span_M hi];omega

def starts (a:Nat):Net := [direct (a+14),direct (a+4),direct 4,helper]
def fan (j:Nat):Net := [climb j 4,climb j 2,drop (j-2) 2,drop (j-4) 4]
def double (a:Nat):Net := (fan (a+14)++fan (a+4))++starts a

theorem starts_ok (ha:20≤a) (hw:w=a+18) (hn:w≤n) :
    Legal (starts a) ∧ Fits (starts a) w ∧ total (delta n) (starts a)=2*(a:Int)+22:=by
  obtain ⟨cl,fit⟩:=seed (w:=w) (by omega)
  have step:∀i:Nat,2≤i→∀t:Net,Legal t→Legal (direct i::t):=by
    intro i g t h
    exact .step h List.mem_cons_self List.mem_cons_self (direct_ok g)
  refine ⟨step _ (by omega) _ (step _ (by omega) _ (step _ (by decide) _ cl)),
    direct_fits (direct_fits (direct_fits fit (by omega)) (by omega)) (by omega),?_⟩
  have h:2≤n:=by omega
  simp only [starts,total_cons,direct_delta h (show 2≤a+14 by omega),
    direct_delta h (show 2≤a+4 by omega),direct_delta h (show 2≤4 by decide),seed_free h]
  have e:total (delta n) []=0:=rfl
  omega

theorem ready_fan (ha:20≤a) (hw:w=a+18) (hn:w≤n) (hub:j=a+4 ∨ j=a+14) :
    (∀c∈fan j,Ready (starts a) c) ∧ Fits (fan j) w ∧ total (delta n) (fan j)=6:=by
  have ab:M j∈1::labels (starts a):=by
    rcases hub with e|e <;> rw [e] <;> simp [starts,labels,direct]
  have two:M 2∈1::labels (starts a):=List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨helper,by simp [starts],rfl⟩)
  have four:M 4∈1::labels (starts a):=List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨direct 4,by simp [starts],rfl⟩)
  obtain ⟨c4,_,f4,h4,_⟩:=cost_steps (i:=j) (d:=4) (by omega) (by decide) (by omega) hn
  obtain ⟨c2,_,f2,h2,_⟩:=cost_steps (i:=j) (d:=2) (by omega) (by decide) (by omega) hn
  obtain ⟨_,d4,g4,_,r4⟩:=cost_steps (i:=j-4) (d:=4) (by omega) (by decide) (by omega) hn
  obtain ⟨_,d2,g2,_,r2⟩:=cost_steps (i:=j-2) (d:=2) (by omega) (by decide) (by omega) hn
  refine ⟨?_,?_,?_⟩
  · intro c m
    simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨c4,four,ab⟩
    · exact ⟨c2,two,ab⟩
    · exact ⟨d2,two,by simp only [drop,show j-2+2=j by omega];exact ab⟩
    exact ⟨d4,four,by simp only [drop,show j-4+4=j by omega];exact ab⟩
  · intro c m
    simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact f4 _ List.mem_cons_self
    · exact f2 _ List.mem_cons_self
    · exact g2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact g4 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [fan,total_cons,h4,h2,r2,r4]
  rfl

#print axioms ready_fan
end WordBits.Two

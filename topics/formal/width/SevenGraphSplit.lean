import SevenGraphShapes
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

variable {w:Nat}

theorem Frame.both_table (f:Frame M J H T L r) (base:M=2^w)
    (sq:M*M≤H) (three:Three M J H) (both:Both M J H) :
    ∃a b, Small M a ∧ Small M b ∧ Table M J H a b a b := by
  obtain ⟨⟨a,sa,plus⟩,b,sb,minus⟩ := both
  have eq : H-J=2*b ∧ ∃p:Nat,1≤p ∧ H=2^p*a+b := by
    obtain ⟨s,_,es⟩ := plus
    obtain ⟨q,_,er⟩ := minus
    have big:=f.big
    have lo:=large_sq big
    have jh:=f.above
    have mj:=f.middle
    have pa:=sa.1
    have la:=sa.2.1
    have s2 : 2≤s := by
      rcases Nat.lt_or_ge s 2 with h|h
      · have:=Int.mul_le_mul_of_nonneg_right (up (show s≤1 by omega)) (by omega : 0≤a)
        omega
      exact h
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le s2
    rw [show s=v+1+1 by omega,Int.pow_succ] at es
    have od := f.odd.add_even v (-a)
    have es' : H-J=2^1*(H+2^(v+1)*(-a)) := by grind
    have h := (fact (by omega : 0<H-J) od es').1
    have k := (fact (by omega : 0<H-J) sb.2.2 er).1
    rw [show q=1 by omega,Int.pow_one] at er
    exact ⟨er,v+1,by omega,by grind⟩
  obtain ⟨dif,p,hp,e⟩:=eq
  have ga:Gate a b H := .inl ⟨p,hp,.inr (.inr (by omega))⟩
  refine ⟨a,b,sa,sb,?_⟩
  intro x y pair
  rcases shape pair with ⟨sx,sy,g⟩|⟨xj,yj⟩|⟨c,sc,s,g⟩
  · exact .inl (anchor_unique base f.big sq sx sy sa sb g ga)
  · subst x;subst y;exact (f.not_double base sq three pair.2.2).elim
  rcases f.crossing sc g with ⟨k,hk,v,sv,ev⟩|u|u
  · have := large_sq f.big
    have := sb.2.1
    have := (sv.bounds sc).1
    have := times_two k hk f.near.1
    have := f.big
    have := sb.1
    have := f.middle
    omega
  · exact .inr (.inl (plus_unique sc sa u plus ▸ s.reverse))
  exact .inr (.inr (minus_unique sc sb u minus ▸ s.reverse))

theorem square (hw:9≤w) (base:M=2^w) (high:2^(3*w-7)≤H) : M*M≤H := by
  rw [base,←Int.pow_add]
  exact Int.le_trans (up (by omega)) high

theorem Frame.split (f:Frame M J H T L r) (hw:9≤w) (base:M=2^w)
    (high:2^(3*w-7)≤H) (three:Three M J H) :
    (∃a b, Small M a ∧ Small M b ∧ Table M J H a b a b) ∨
    ∃a B C d b c η p k s,Stage w M J H a B C d b c η p k s ∧ Table M J H a B C d := by
  have sq:=square hw base high
  by_cases both:Both M J H
  · exact .inl (f.both_table base sq three both)
  obtain ⟨a,B,C,d,sa,sb,sc,sd,⟨p,hp,b,eb,e1⟩,⟨k,hk,c,ec,e2⟩,mix,tab⟩:=
    f.ordinary base sq three both
  have last : ∃η:Int,∃s:Nat, (η=1 ∨ η= -1) ∧ 1≤s ∧ H+η*J=2^s*d := by
    rcases mix with ⟨s,hs,e⟩|⟨s,hs,e⟩
    · exact ⟨1,s,.inl rfl,hs,by simpa using e⟩
    exact ⟨-1,s,.inr rfl,hs,by rw [Int.neg_mul,Int.one_mul];omega⟩
  obtain ⟨η,s,sign,hs,e3⟩:=last
  exact .inr ⟨a,B,C,d,b,c,η,p,k,s,⟨hw,base,high,f.middle,f.above,f.near.2.2,f.odd,
    sa,sb,sc,sd,hp,hk,hs,eb,ec,sign,e1,e2,e3⟩,tab⟩

#print axioms Frame.split
end Safe.Seven.Graph

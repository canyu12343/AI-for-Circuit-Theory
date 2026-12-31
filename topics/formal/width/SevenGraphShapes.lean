import SevenGraphFrame
import DualShape
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

def Table (M J H a b c d:Int) :=
  ∀x y,Pair M J H x y → Same x y a b ∨ Same x y J c ∨ Same x y J d

theorem Frame.crossing (f:Frame M J H T L r) (sm:Small M c) (g:Gate H J c) :
    Input H J c ∨ Mix H J c := by
  have t : Small H c:=⟨sm.1,Int.lt_trans sm.2.1
    (Int.lt_of_le_of_lt f.middle f.above),sm.2.2⟩
  rcases tall f.near t (Safe.Dyad.gate_rot g) with ⟨p,hp,e|e⟩|⟨p,hp,e|e⟩
  · exact .inl ⟨p,hp,-c,.inr rfl,by omega⟩
  · exact .inl ⟨p,hp,c,.inl rfl,by omega⟩
  · exact .inr (.inl ⟨p,hp,e.symm⟩)
  exact .inr (.inr ⟨p,hp,e.symm⟩)

theorem Frame.one_in (z:Frame M J H T L r) (sa:Small M a) (sb:Small M b)
    (g:Input H J a) (k:Input H J b) : a=b := by
  obtain ⟨p,hp,u,su,h⟩ := g
  obtain ⟨q,hq,v,sv,e⟩ := k
  obtain ⟨u1,u2⟩ := su.bounds sa
  obtain ⟨v1,v2⟩ := sv.bounds sb
  have m := z.middle
  have a0 := sa.1
  have b0 := sb.1
  rcases Nat.lt_trichotomy p q with l|eq|l
  · have g := Int.mul_le_mul_of_nonneg_right (gap_shift hp l) (by omega : 0≤J)
    rw [Int.add_mul] at g;omega
  · subst p;unfold Signed at *;omega
  · have g := Int.mul_le_mul_of_nonneg_right (gap_shift hq l) (by omega : 0≤J)
    rw [Int.add_mul] at g;omega

theorem Frame.no_joint (f:Frame M J H T L r) (g:Gate J J H)
    (sm:Small M a) (edge:Gate H J a) : False := by
  have aux (h:Tall H J J) : J∣H := by
    obtain ⟨p,_,eq|eq⟩:=h
    · exact ⟨2^p-1,by grind⟩
    exact ⟨2^p+1,by grind⟩
  obtain ⟨t,ht⟩:= (tall f.near f.near g).elim aux aux
  have dv : J∣a := by
    rcases f.crossing sm edge with ⟨p,_,u,su,e⟩|⟨p,_,e⟩|⟨p,_,e⟩
    · rcases su with rfl|rfl
      · exact ⟨t-2^p,by grind⟩
      · exact ⟨2^p-t,by grind⟩
    · exact odd_remove (p:=p) f.near.2.2 ⟨t+1,by grind⟩
    · exact odd_remove (p:=p) f.near.2.2 ⟨t-1,by grind⟩
  have := Int.le_of_dvd sm.1 dv
  have := sm.2.1
  have := f.middle
  omega

theorem Frame.not_double {w:Nat} (f:Frame M J H T L r) (base:M=2^w)
    (sq:M*M≤H) (three:Three M J H) : ¬Gate J J H := by
  intro g
  have ua : Safe.Dual.Single M J H (Anchors M H) := by
    rintro a b c d _ _ ⟨sa,sb,u⟩ ⟨sc,sd,v⟩
    exact anchor_unique base f.big sq sa sb sc sd u v
  apply pigeon three ua uniqueD
  intro a b p
  rcases shape p with an|dd|⟨c,sc,_,gc⟩
  · exact .inl an
  · exact .inr dd
  exact (f.no_joint g sc gc).elim

theorem Frame.ordinary {w:Nat} (f:Frame M J H T L r) (base:M=2^w)
    (sq:M*M≤H) (three:Three M J H) (one:¬Both M J H) :
    ∃ a B C d, Small M a ∧ Small M B ∧ Small M C ∧ Small M d ∧
      Input H a B ∧ Input H J C ∧ Mix H J d ∧ Table M J H a B C d := by
  have ua : Safe.Dual.Single M J H (Anchors M H) := by
    rintro a b c d _ _ ⟨sa,sb,u⟩ ⟨sc,sd,v⟩
    exact anchor_unique base f.big sq sa sb sc sd u v
  have ui : Safe.Dual.Single M J H (With M J (Input H J)) := uniqueWith f.one_in
  have um : Safe.Dual.Single M J H (With M J (Mix H J)) := uniqueWith (mix_unique one)
  have nd := f.not_double base sq three
  have cv (a b:Int) (k:Pair M J H a b) :
      Anchors M H a b ∨ With M J (Input H J) a b ∨ With M J (Mix H J) a b := by
    rcases shape k with an|⟨e,h⟩|⟨c,sc,s,g⟩
    · exact .inl an
    · subst a;subst b;exact (nd k.2.2).elim
    rcases f.crossing sc g with i|m
    · exact .inr (.inl ⟨c,sc,s,i⟩)
    exact .inr (.inr ⟨c,sc,s,m⟩)
  have exa : ∃a b,Small M a ∧ Small M b ∧ Input H a b ∧ Gate a b H := by
    apply Classical.byContradiction;intro miss
    apply pigeon three ui um
    intro a b k
    rcases cv a b k with ⟨sa,sb,g⟩|h
    · rcases incident f.big sq sa sb g with e|e
      · exact (miss ⟨a,b,sa,sb,e,g⟩).elim
      exact (miss ⟨b,a,sb,sa,e,g.swap⟩).elim
    exact h
  have exc : ∃c,Small M c ∧ Input H J c := by
    apply Classical.byContradiction;intro miss
    apply pigeon three ua um
    intro a b k
    rcases cv a b k with z|⟨c,sc,_,g⟩|m
    · exact .inl z
    · exact (miss ⟨c,sc,g⟩).elim
    exact .inr m
  have exd : ∃d,Small M d ∧ Mix H J d := by
    apply Classical.byContradiction;intro miss
    apply pigeon three ua ui
    intro a b k
    rcases cv a b k with z|i|⟨c,sc,_,g⟩
    · exact .inl z
    · exact .inr i
    exact (miss ⟨c,sc,g⟩).elim
  obtain ⟨a,b,sa,sb,i,g⟩:=exa
  obtain ⟨c,sc,j⟩:=exc
  obtain ⟨d,sd,m⟩:=exd
  refine ⟨a,b,c,d,sa,sb,sc,sd,i,j,m,?_⟩
  intro x y p
  rcases cv x y p with ⟨sx,sy,h⟩|⟨u,su,s,e⟩|⟨u,su,s,e⟩
  · exact .inl (anchor_unique base f.big sq sx sy sa sb h g)
  · exact .inr (.inl (f.one_in su sc e j ▸ s.reverse))
  exact .inr (.inr (mix_unique one su sd e m ▸ s.reverse))
#print axioms Frame.ordinary
end Safe.Seven.Graph

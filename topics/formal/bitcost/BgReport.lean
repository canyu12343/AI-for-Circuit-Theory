import BgFrame
namespace LP
open WordBits WordBits.Lowpass WordBits.ByCase

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

variable {b u:Int} {n:Nat} {f:Cell→Int} {c:Cell} {l:Net} {q:Bool} {H:List Nat}

def optimum (b:Int) := min (25*b+59) (min (26*b+42) (27*b+33))

def AtDepth (l:Net) (d:Nat) := (∀c∈l,c.r=0) ∧ ∀h,Staged l h→d≤h

def Profile (b:Int) (f:Cell→Int) (l:Net) :=
  (l.length=25 ∧ total f l=25*b+59 ∧ AtDepth l 9) ∨
  (l.length=26 ∧ Solves l augmented ∧ total f l=26*b+42 ∧ AtDepth l 6) ∨
  (l.length=27 ∧ Solves l paired ∧ total f l=27*b+33 ∧ AtDepth l 6)

def Report (b u:Int) (f:Cell→Int) (l:Net) :=
  optimum b≤total f l ∧
  (l.length=26→26*b+42≤total f l ∧ (total f l=26*b+42→Solves l augmented ∧ AtDepth l 6)) ∧
  (1≤u→total f l=optimum b→Profile b f l)

structure Fixed (b:Int) (f:Cell→Int) : Prop where
  small:OptimumAt filter15 25 lp25 f (25*b+59) 9
  middle:OptimumAt augmented 26 lp26 f (26*b+42) 6
  large:OptimumAt paired 27 lp27 f (27*b+33) 6

theorem fixed_prices (hn:5≤n) (s:AddRight n b f) : Fixed b f:=
  ⟨minimum25 hn s,minimum_with_3 hn s,minimum_with_both hn s⟩

theorem strict (a:26*b+42<total f l) : Report b u f l:=by
  unfold Report optimum
  exact ⟨by omega,fun _=>⟨by omega,fun _=>by omega⟩,fun _ _=>by omega⟩

theorem enough_many (len:27≤l.length) (h:27*b+33+u≤total f l) (nn:0≤u) :
    Report b u f l:=by
  unfold Report optimum
  exact ⟨by omega,fun _=>by omega,fun _ _=>by omega⟩

theorem Frame.ge (p:Frame q l H) : 25+H.length≤l.length:=by
  rw [←p.length];exact shortened _ _

theorem Frame.gap (p:Frame q l H) (s:Policy q b u f) {v:Nat} (g:Gap (keep q l) v) :
    (25+(H.length:Int))*b+(v:Int)+(if 25+H.length<l.length then u else 0)≤total f l:=by
  have a:=g.cost b
  rw [p.length,Int.natCast_add] at a
  exact Int.le_trans (Int.add_le_add a (Int.le_refl _)) (p.price s)

theorem Frame.no_aux (p:Frame q l []) (s:Policy q b u f) (k:Fixed b f) :
    Report b u f l:=by
  have len:=p.ge
  rw [List.length_nil] at len
  by_cases eq:l.length=25
  · have a:=k.small.2.2.2.2.2 _ p.original (by omega)
    have val:=a.2.1
    refine ⟨by unfold optimum;omega,fun _=>by omega,?_⟩
    intro _ e
    unfold optimum at e
    have v:total f l=25*b+59:=by omega
    exact .inl ⟨eq,v,a.2.2 v⟩
  have w:=p.gap s (special0.lower p.wide p.perm)
  have nn:=s.nonneg
  rw [List.length_nil,ite_eq_left (by omega)] at w
  simp only [Int.natCast_zero,Int.add_zero] at w
  apply strict
  by_cases e:11≤b
  · have:=s.expensive e;omega
  omega

theorem Frame.one_aux {x:Nat} (p:Frame q l [x]) (s:Policy q b u f) (k:Fixed b f) :
    Report b u f l:=by
  have v:=p.elig x List.mem_cons_self
  have lower:=(single_hit x v).lower p.wide p.perm
  have first:=p.gap s lower
  have nn:=s.nonneg
  simp only [List.length_cons,List.length_nil] at first
  by_cases e:x=3
  · subst x
    have main:=p.three List.mem_cons_self
    have len:=p.ge
    simp only [List.length_cons,List.length_nil] at len
    by_cases l26:l.length=26
    · have a:=k.middle.2.2.2.2.2 _ main (by omega)
      have low:=a.2.1
      refine ⟨by unfold optimum;omega,fun _=>⟨low,fun h=>⟨main,a.2.2 h⟩⟩,?_⟩
      intro _ e
      unfold optimum at e
      have z:total f l=26*b+42:=by omega
      exact .inr (.inl ⟨l26,main,z,a.2.2 z⟩)
    cases q
    · have info:=s.extra rfl
      rw [ite_eq_left rfl,ite_eq_left (by omega)] at first
      unfold Report optimum
      refine ⟨by omega,fun _=>by omega,fun _ _=>by omega⟩
    have a:=p.gap s (special1.lower p.ready p.perm)
    simp only [List.length_cons,List.length_nil] at a
    rw [ite_eq_left (by omega)] at a
    unfold Report optimum
    exact ⟨by omega,fun _=>by omega,fun _ _=>by omega⟩
  rw [ite_eq_right e] at first
  apply strict
  split at first <;> omega

theorem Frame.high (p:Frame q l H) (s:Policy q b u f) (m:2≤H.length)
    (h:High (keep q l) H) : Report b u f l:=by
  have nn:=s.nonneg
  have price:=p.price s
  have len:=p.ge
  have val:raw b (keep q l)≤total f l:=by split at price <;> omega
  rw [raw,p.length,Int.natCast_add] at val
  have c:=Int.mul_nonneg (show 0≤(H.length:Int)-2 by omega) (show 0≤b-8 by have:=s.lo;omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at c
  rw [Int.add_mul] at val
  unfold High at h
  unfold Report optimum
  exact ⟨by omega,fun _=>by omega,fun _ _=>by omega⟩

theorem Frame.many_aux (p:Frame q l H) (s:Policy q b u f) (k:Fixed b f) (m:2≤H.length) :
    Report b u f l:=by
  rcases escape m p.elig p.nd p.wide p.pref p.perm with high|⟨pair,low⟩
  · exact p.high s m high
  have len:=p.ge
  have hh:H.length=2:=pair.length_eq
  by_cases U:l.length=27
  · have h:=p.pair pair
    have a:=k.large.2.2.2.2.2 _ h (by omega)
    have z:=a.2.1
    refine ⟨by unfold optimum;omega,fun _=>by omega,?_⟩
    intro _ e
    unfold optimum at e
    have value:total f l=27*b+33:=by omega
    exact .inr (.inr ⟨U,h,value,a.2.2 value⟩)
  have price:=p.gap s low
  rw [hh,ite_eq_left (by omega)] at price
  exact enough_many (by omega) (by omega) s.nonneg

theorem policy_report (s:Policy q b u f) (k:Fixed b f) (ok:Solves l filter15)
    (fit:Fits l 11) (nd:Distinct l) : Report b u f l:=by
  obtain ⟨H,p⟩:=project ok fit nd q
  match H with
  | []=>exact p.no_aux s k
  | [_]=>exact p.one_aux s k
  | _::_::_=>exact p.many_aux s k (by simp)

#print axioms policy_report
end LP

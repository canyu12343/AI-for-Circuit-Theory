import ByPending
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}


theorem after_three (q:Tight a n w u l d) (o:Other u) (pu:Pick i u)
    (len:3≤l.length) : (i:Int)<balance n l d ∧ d=0:=by
  cases l with
  | nil=>simp at len
  | cons c l=>
    rw [List.length_cons] at len
    by_cases hz:c.z=u
    · have r:=q.head_u hz
      have:=r.1.no_u r.2.1
      omega
    obtain ⟨e,t,chg,pay⟩:=q.head_t hz
    have use:u∈labels l:=by
      by_cases na:u∉labels l
      · have:=t.no_u na;omega
      exact Classical.byContradiction na
    have c0:=nonzero q o hz
    by_cases pos:0<delta n c
    · have lim:=positive_cost q o pu hz pos t (by omega) pay
      have:=mark_credit t o use pu
      by_cases nz:0<e
      · have:=reserve_high t o nz pu;omega
      omega
    have:=q.discharge hz (by omega)
    have:=reserve_high t o (by omega) pu;omega

theorem no_four (q:Tight a n w u l d) (o:Other u) (pu:Pick i u)
    (len:4≤l.length) : False:=by
  cases l with
  | nil=>simp at len
  | cons c l=>
    rw [List.length_cons] at len
    by_cases hz:c.z=u
    · have r:=q.head_u hz
      have:=r.1.no_u r.2.1;omega
    obtain ⟨e,t,chg,pay⟩:=q.head_t hz
    have:=after_three t o pu (by omega)
    have:=nonzero q o hz
    have:=positive_cost q o pu hz (by omega) t (by omega) pay
    omega

theorem MatchNet.only_seed (s:MatchNet a k n w l) :
    3∈labels l ∧ Tight a n w 3 l 0:=by
  obtain ⟨u,m,away,q⟩:=s.witness
  by_cases mers:∃b,u=M b
  · obtain ⟨b,rfl⟩:=mers
    have eq:=s.mersenne q m away
    exact ⟨eq ▸ m,eq ▸ q⟩
  have o:Other u:=fun i e=>mers ⟨i,e⟩
  obtain ⟨i,pu⟩:=pick_exists (q.legal.good q.fit m).1
  exact (no_four q o pu (by have:=s.len;have:=s.hk;omega)).elim

#print axioms MatchNet.only_seed

end WordBits.ByCase

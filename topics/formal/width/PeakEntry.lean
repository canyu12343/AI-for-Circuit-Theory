import PeakView
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

open Safe.Seven.Mesh Safe.Seven.Check

theorem short_t {x y t : Int} (hw : 14≤w) (eqM : M=2^w)
    (sy : Small M y) (hi : f≤ -47) (r : Row w 5 0 a f x y t) : t∈ts := by
  obtain ⟨lt,gt,sg,_⟩ := r
  rw [show K 5=4 by decide] at lt gt
  have ne : t≠4 := by
    intro e;subst t
    have eq : W w 5*4=M := by
      rw [eqM]
      exact pow_prod (m:=w-(7-5)) (n:=2) (by omega)
    rw [eq] at sg
    have := sg.bounds sy
    omega
  simp [ts]
  omega

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem sheet (small : h≤5) (below : H<2^(3*w-7)) :
    View (panel f) (w-8) M J H a B C d := by
  obtain ⟨eh,ei,lo,hi,ra,rb,rc,rd⟩ := z.slot small below
  subst h;subst i
  have hw := z.hw
  have m := z.big
  have k : w-8+1=w-7 := by omega
  have cap : 512*2^(w-8)≤H := by
    have e : 512*2^(w-8)=2*M := by
      rw [z.base]
      exact (pow_prod (m:=9) (n:=w-8) (show 9+(w-8)=1+w by omega)).trans
        (pow_prod (m:=1) (n:=w) rfl).symm
    have := square hw z.base z.high
    have := large_sq (show 8≤M by omega)
    omega
  refine ⟨by omega,z.mid,z.top,z.oj,cap,?_,?_,?_,?_,?_,?_⟩
  · rw [k];exact ra.symm
  · rw [k];exact rb.symm
  · rw [k];change (-128-4*f)*2^(w-7)+ -f=C;omega
  · rw [k];exact rd.symm
  · intro x y sx sy gate
    rw [k]
    obtain ⟨t,e|e⟩ := z.coverage sx sy gate
    · have ht := short_t hw z.base sy hi e
      obtain ⟨r,oz,pl⟩ := row_spec hw ra lo hi t ht
      exact ⟨entry f t,List.mem_map_of_mem ht,.inl (same_row sx sy e r oz pl)⟩
    have ht := short_t hw z.base sx hi e
    obtain ⟨r,oz,pl⟩ := row_spec hw ra lo hi t ht
    have sr := same_row sy sx e r oz pl
    exact ⟨entry f t,List.mem_map_of_mem ht,.inr ⟨sr.1,sr.2⟩⟩
  · intro p hp
    change p∈ts.map (entry f) at hp
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp hp
    rw [k,←eq]
    exact z.rowGate (row_spec hw ra lo hi t ht).1

end Frame

theorem reduction (coarse : Seven.Classification) (finite : Working (Nine.map panel)) :
    Classification := by
  intro w M J H a B C d b c η p r s z
  rcases (show H<2^(3*w-7) ∨ 2^(3*w-7)≤H by omega) with low|high
  · rcases z.cases with l|l|l|⟨u,f,h,i,q,k⟩
    · exact .inl l
    · exact .inr (.inl l)
    · exact .inr (.inr (.inl l))
    obtain ⟨τ,g,tt,gt,og,eg⟩ := k.eqG
    have fr : Frame w M J H a B C d b c η p r s u f h i q τ g := ⟨k,tt,gt,og,eg⟩
    refine .inr (.inr (.inr ?_))
    by_cases small : h≤5
    · obtain ⟨_,_,lo,hi,_⟩ := fr.slot small low
      obtain ⟨p,ok⟩ := finite (panel f) (List.mem_map_of_mem (in_nine lo hi fr.oddF))
      exact (fr.sheet small low).handles ok
    exact fr.wide (by omega)
  exact coarse (w:=w) (p:=p) (r:=r) (s:=s)
    ⟨by have:=z.hw;omega,z.base,high,z.mid,z.top,z.oj,z.oh,z.sa,z.sb,z.sc,z.sd,z.pp,z.pr,z.ps,
      z.sb',z.sc',z.sign,z.eq1,z.eq2,z.eq3⟩

#print axioms Frame.sheet
#print axioms reduction
end Safe.Peak

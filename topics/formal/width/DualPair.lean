import DualRules
import MCScale

/- Compression of a strict maximum shared by two equations.
The large endpoint can never be the shifted quantity. The difference
of the two low terms therefore consists of two equally scaled odd inputs. -/
namespace Safe.Dual
open Gap Safe.Dyad
variable {H a b c d t : Int} {p q : Nat}

theorem Same.reverse (s : Same a b c d) : Same c d a b := by
  unfold Same at *;omega
theorem Same.left (s : Same a b c d) : Same b a c d := by
  unfold Same at *;omega
theorem Same.right (s : Same a b c d) : Same a b d c := by
  unfold Same at *;omega

theorem rev (g : Gate a b t) : Gate t b a := by
  exact (gate_rot g).swap

theorem times_two (p : Nat) (lo : 1≤p) (pa : 0<a) : 2*a≤2^p*a := by
  exact Int.mul_le_mul_of_nonneg_right (show (2:Int)≤2^p from pow_le lo) (by omega)

theorem twice_impossible (pt : 0<t) (ot : IsOdd t) (lt : t<H) (oh : IsOdd H)
    (g : Gate H H t) : False := by
  rcases g with ⟨p,lo,e⟩|⟨p,lo,e⟩|⟨p,lo,e⟩
  · have := times_two p lo (by omega : 0<H);omega
  · have := times_two p lo (by omega : 0<H);omega
  have big := times_two p lo pt
  have eq : 2^p*t=2^1*H := by omega
  have hi := Int.mul_pos (pow_pos p) pt
  have same := (fact hi ot rfl).2.symm.trans (fact hi oh eq).2
  omega

def Tall (H a b : Int) := ∃ p : Nat, 1≤p ∧ (2^p*a=H+b ∨ 2^p*a=H-b)

theorem tall (ga : Small H a) (gb : Small H b) (g : Gate a b H) :
    Tall H a b ∨ Tall H b a := by
  obtain ⟨pa,la,_⟩ := ga
  obtain ⟨pb,lb,_⟩ := gb
  rcases g with ⟨p,lo,e⟩|⟨p,lo,e⟩|⟨p,lo,e⟩
  · have := times_two p lo pa
    exact .inl ⟨p,lo,by omega⟩
  · have := times_two p lo pb
    exact .inr ⟨p,lo,by omega⟩
  have := times_two p lo (by omega : 0<H)
  omega

theorem split_diff (ga : Small H a) (gb : Small H b) (gc : Small H c) (gd : Small H d)
    (g : Tall H a b) (f : Tall H c d) (ne : ¬Same a b c d) :
    ∃ y, Small H y ∧ Gate a c y ∧ Gate b d y := by
  obtain ⟨pa,la,oa⟩ := ga
  obtain ⟨pb,lb,ob⟩ := gb
  obtain ⟨pc,lc,oc⟩ := gc
  obtain ⟨pd,ld,od⟩ := gd
  obtain ⟨p,lp,ep⟩ := g
  obtain ⟨q,lq,eq⟩ := f
  have uneq : 2^p*a≠2^q*c := by
    intro he
    have hi := Int.mul_pos (pow_pos p) pa
    have ac := (fact hi oa rfl).2.symm.trans (fact hi oc he).2
    exact ne (.inl ⟨ac,by omega⟩)
  let z := ((2^p*a-2^q*c).natAbs:Int)
  have pos : 0<z := by unfold z;omega
  have hi : Tri (2^p*a) (2^q*c) z := by unfold Tri z;omega
  have lo : Tri b d z := by unfold Tri z;omega
  have even : ∃ v, z=2*v := by
    obtain ⟨vb,eb⟩ := ob
    obtain ⟨vd,ed⟩ := od
    unfold Tri at lo
    exact ⟨z/2,by omega⟩
  obtain ⟨r,y,h⟩ := decomp z
  obtain ⟨oy,e⟩ := h pos
  have pr := pow_pos r
  have py : 0<y := by
    by_cases ok : 0<y
    · exact ok
    have := Int.mul_le_mul_of_nonneg_left (by omega : y≤0) (by omega : (0:Int)≤2^r)
    omega
  have large : 1≤r := by
    by_cases zero : r=0
    · subst r
      obtain ⟨v,hv⟩ := even
      obtain ⟨u,hu⟩ := oy
      rw [Int.pow_zero,Int.one_mul] at e
      omega
    omega
  have low := times_two _ large py
  have lim : y<H := by unfold Tri at lo;omega
  refine ⟨y,⟨py,lim,oy⟩,?_,?_⟩
  · rw [e] at hi
    exact Tri.gate oa oc oy hi
  exact .inr (.inr ⟨r,large,by unfold Tri at lo;omega⟩)

/-- The two gates through H can be reassociated through one value < H. -/
theorem reroute (ga : Small H a) (gb : Small H b) (gc : Small H c) (gt : Small H t)
    (g : Gate a b H) (f : Gate H c t) (ne : ¬Same a b c t) :
    ∃ y, Small H y ∧ ((Gate a c y ∧ Gate y b t) ∨ (Gate b c y ∧ Gate y a t)) := by
  rcases tall ga gb g with ag|bg <;> rcases tall gc gt (rev f).swap with cg|tg
  · obtain ⟨y,sy,ac,bt⟩ := split_diff ga gb gc gt ag cg ne
    exact ⟨y,sy,.inl ⟨ac,rev bt.swap⟩⟩
  · obtain ⟨y,sy,at₁,bc⟩ := split_diff ga gb gt gc ag tg (fun h => ne h.right)
    exact ⟨y,sy,.inr ⟨bc,rev at₁.swap⟩⟩
  · obtain ⟨y,sy,bc,at₁⟩ := split_diff gb ga gc gt bg cg (fun h => ne h.left)
    exact ⟨y,sy,.inr ⟨bc,rev at₁.swap⟩⟩
  obtain ⟨y,sy,bt,ac⟩ := split_diff gb ga gt gc bg tg (fun h => ne h.left.right)
  exact ⟨y,sy,.inl ⟨ac,rev bt.swap⟩⟩

#print axioms reroute
end Safe.Dual

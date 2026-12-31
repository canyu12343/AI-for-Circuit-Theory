import McParity

namespace ParitySeven
open Gap FreeCut
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 1800000

variable {N t : Nat} {x y : Int}


theorem mono (h : 4≤x) {i j : Nat} (lt : i<j) : 4*x^i≤x^j := by
  have f := Int.mul_le_mul_of_nonneg_right h (show 0≤x^i from Int.pow_nonneg (by omega))
  rw [Int.mul_comm x,← Int.pow_succ] at f
  by_cases u:i+1=j
  · subst j;exact f
  exact Int.le_trans f (Int.le_of_lt (Int.pow_lt_pow_of_lt (a:=x) (by omega) (show i+1<j by omega)))

theorem ascending (h : 4≤x) :
    1<D1 x ∧ D1 x<D2 x ∧ D2 x<D x ∧ D x<C1 x ∧ C1 x<C2 x ∧ C2 x<C x ∧
    x^12<D x ∧ D x<x^13 ∧ x^29<C x ∧ C x<x^30 := by
  have a:=mono h (show 0<2 by decide)
  have b:=mono h (show 2<4 by decide)
  have c:=mono h (show 4<12 by decide)
  have d:=mono h (show 12<13 by decide)
  have e:=mono h (show 13<14 by decide)
  have f:=mono h (show 14<15 by decide)
  have g:=mono h (show 15<29 by decide)
  have i:=mono h (show 29<30 by decide)
  have z:C2 x=1+x^14+x^29 := by unfold C2 C1;grind
  rw [Int.pow_zero] at a
  rw [z,cSeries,dSeries]
  simp only [D2,D1,C1]
  omega

theorem smallTerm (h : 4≤x) : x^27*D x < x^40 ∧ C x<x^27*D x := by
  obtain ⟨_,_,_,_,_,_,d,e,_,c⟩:=ascending h
  have u:0<x^27:=Int.pow_pos (by omega)
  have f:=Int.mul_lt_mul_of_pos_left e u
  have g:=Int.mul_lt_mul_of_pos_left d u
  rw [← Int.pow_add] at f g
  have b:=Int.pow_lt_pow_of_lt (a:=x) (by omega) (show 30<39 by decide)
  exact ⟨f, Int.lt_trans c (Int.lt_trans b g)⟩

theorem positive (h : 4≤x) : 0<P x ∧ 0<V1 x ∧ C x<T x := by
  obtain ⟨a,b,c,_,_,_,_,e,m,_⟩:=ascending h
  have g:=smallTerm h
  have v:=Int.mul_lt_mul_of_pos_right g.1 (show 0<D x by omega)
  have p:=Int.mul_lt_mul_of_pos_left e (show 0<x^40 from Int.pow_pos (by omega))
  have s:=Int.mul_lt_mul_of_pos_left m (show 0<x^29 from Int.pow_pos (by omega))
  rw [← Int.pow_add] at p s
  change x^40*D x<x^53 at p
  change x^58<x^29*C x at s
  have n:=Int.pow_lt_pow_of_lt (a:=x) (by omega) (show 53<58 by decide)
  have j:x^27*(D x ^ 2)=x^27*D x*D x := by grind
  have eq:=fourfold x
  rw [j] at eq
  have y:0<x^29:=Int.pow_pos (by omega)
  have k:=Int.mul_pos (show 0<1+x^2 by have z:0<x^2:=Int.pow_pos (by omega);omega)
      (show 0<C x by omega)
  have f:0<V1 x := by unfold V1;omega
  have r:=Int.pow_lt_pow_of_lt (a:=x) (by omega) (show 0<14 by decide)
  have w:=Int.mul_lt_mul_of_pos_right r (show 0<C x by omega)
  rw [Int.pow_zero,Int.one_mul] at w
  rw [sixEq]
  unfold P
  exact ⟨by omega,f,by omega⟩

theorem positiveH (h : 2≤y) : 0<H y := by
  have hx:4≤y^2 := by
    have := Int.mul_le_mul_of_nonneg_right h (by omega : 0≤y)
    rw [Int.pow_succ, Int.pow_one]
    omega
  obtain ⟨a,b,c,_,_,_,_,e,m,_⟩:=ascending hx
  have t:=Int.pow_lt_pow_of_lt (a:=y) (by omega) (show 27<28 by decide)
  have u:=Int.mul_lt_mul_of_pos_right t (show 0<D (y^2) by omega)
  have v:=Int.mul_lt_mul_of_pos_left e (show 0<y^28 from Int.pow_pos (by omega))
  rw [←Int.pow_mul,←Int.pow_add] at v
  rw [←Int.pow_mul] at m
  change y^28*D (y^2)<y^54 at v
  change y^58<C (y^2) at m
  have p:=Int.pow_lt_pow_of_lt (a:=y) (by omega) (show 54<58 by decide)
  unfold H
  omega

theorem distinct (h : 4≤x) : (1::targets x).Nodup := by
  obtain ⟨a,b,c,d,e,f,_⟩:=ascending h
  have v:=(positive h).2.2
  simp only [targets,bank,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,not_or]
  repeat' first | assumption | constructor | omega | simp

#print axioms positive
#print axioms positiveH
#print axioms distinct
end ParitySeven

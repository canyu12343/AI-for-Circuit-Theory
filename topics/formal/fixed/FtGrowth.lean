import FtLayout

namespace Fixed.Ratios
namespace Layout
variable {m : Nat} (L : Layout m)

private theorem singleStep {a b c : Axis} {X U V : Pair}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x y z u v : Int} {X1 : Pair}
    (hx : X.oriented a b x)
    (hu : U.oriented a b u)
    (hv : V.oriented b c v)
    (step : X1.edge a c)
    (relY : X.link ⟨a,c,y⟩ V)
    (relZ : (Pair.mk a c y).link ⟨b,c,z⟩ U)
    (relX : X.link ⟨b,c,z⟩ X1) : X1.oriented a c (2*x+v-u) := by
  obtain ⟨r,hr⟩ := Pair.orientEdge step
  have h1 := Pair.orientLink ab ac bc hx (.inl rfl) hv relY
  have h2 := Pair.orientLink ab ac bc hu (.inl rfl) (.inl rfl) relZ.turn.turn
  have h3 := Pair.orientLink ab ac bc hx hr (.inl rfl) relX.switch
  rwa [show 2*x+v-u = r by omega]

def alternate (i : Nat) (u v : Int) : Int := if i%2 = 0 then u else v

def prediction (i : Nat) (u v w : Int) : Int :=
  (2:Int)^i*(u+w-v) - alternate i (u+w-v) (-(u+w-v))

theorem series {u v w : Int} (hU : L.u.oriented L.a L.b u) (hV : L.v.oriented L.a L.c v)
    (hW : L.w.oriented L.b L.c w) (i : Nat) (hi : i ≤ m) :
    ∃ t, (L.x i).oriented L.a (if i%2 = 0 then L.b else L.c) t ∧
         3*(t - alternate i u v) = prediction i u v w := by
  induction i with
  | zero =>
    refine ⟨u, by rw [L.init];exact hU,?_⟩
    simp [prediction,alternate]
  | succ i ih =>
    obtain ⟨t,hx,he⟩ := ih (by omega)
    have h1 := L.first i hi
    have h2 := L.second i hi
    have h3 := L.third i hi
    have h4 := L.step i hi
    have dbl : (2:Int)^(i+1)*(u+w-v)=2*((2:Int)^i*(u+w-v)) := by
      rw [Int.pow_succ,Int.mul_comm _ (2:Int),Int.mul_assoc]
    by_cases odd : i%2 = 0
    · have oo : (i+1)%2 ≠ 0 := by omega
      simp only [odd,ite_true] at hx h1 h2 h3 h4
      simp only [oo,ite_false]
      refine ⟨2*t+w-u,singleStep L.ab L.ac L.bc hx hU hW h4 h1 h2 h3,?_⟩
      simp only [prediction,alternate,odd,oo,ite_true,ite_false,dbl] at he ⊢
      omega
    · have oo : (i+1)%2 = 0 := by omega
      simp only [odd,ite_false] at hx h1 h2 h3 h4
      simp only [oo,ite_true]
      refine ⟨2*t+(-w)-v,singleStep L.ac L.ab L.bc.symm hx hV (Pair.other hW) h4 h1 h2 h3,?_⟩
      simp only [prediction,alternate,odd,oo,ite_true,ite_false,dbl] at he ⊢
      omega

theorem exponential (hm : 2 ≤ m) :
    2^m ≤ 3*(L.x m).exp.natAbs + 4 := by
  obtain ⟨hu,hv,hw⟩ := L.start hm
  obtain ⟨u,hU⟩ := Pair.orientEdge hu
  obtain ⟨v,hV⟩ := Pair.orientEdge hv
  obtain ⟨w,hW⟩ := Pair.orientEdge hw
  have h := L.inventory
  rw [←Pair.orientAbs hU, ←Pair.orientAbs hV, ←Pair.orientAbs hW] at h
  obtain ⟨t,ht,eq⟩ := L.series hU hV hW m (Nat.le_refl _)
  rw [←Pair.orientAbs ht]
  have e : u+w-v = 1 ∨ u+w-v = -1 := by omega
  unfold prediction at eq
  have cast : (2:Int)^m = (↑((2:Nat)^m):Int) := (Int.natCast_pow 2 m).symm
  rcases e with e|e <;> rw [e,cast] at eq <;>
    simp only [Int.mul_one,Int.mul_neg,alternate] at eq <;> split at eq <;> omega

end Layout
end Fixed.Ratios

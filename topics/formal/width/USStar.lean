import USNear
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

theorem Split.star (v:Split w M J H a B C d b c η p r s u f)
    (eqQ:2^u*d=b+η*f) (ea:a=(2^r-η)*d) : Star J a B C d := by
  have k:=v.eqJ
  have pa:=v.sd.1
  have pb:=v.sb.1
  have pc:=v.sc.1
  have pj:=v.mid
  have pos:=v.big
  have eb:=v.sb'
  have ec:=v.sc'
  have e2:=v.eqF
  have jd:J+η*b=2^p*d := by
    rw [v.first, Int.pow_add]
    rcases v.sign with e|e <;> subst η <;> grind
  have jc:η*J+c=η*(2^r*b) := by
    rcases v.sign with e|e <;> subst η <;> grind
  unfold Signed at eb ec
  refine ⟨.inr (.inr ⟨p,v.pp,?_⟩),.inr (.inr ⟨r,v.pr,?_⟩),lift_gate v.pr ?_⟩
  · rcases v.sign with e|e <;> subst η <;> omega
  · have := Int.mul_pos (positive r) pb
    rcases eb with e|e <;> rw [e] at jc <;> (try rw [Int.mul_neg] at jc) <;>
      rcases v.sign with r1|r1 <;> subst η <;> omega
  rcases v.sign with e|e <;> subst η <;> grind

theorem Scene.classify (v:Scene w M J H a B C d b c η p r s) :
    Safe.Seven.Single (b+η*J) ∨
    (Gate a B J ∧ Gate B B C ∧ Gate a a d) ∨
    Star J a B C d ∨ Enough w M J p r s := by
  by_cases low : H+J<2*(M*M) ∨ s≤w
  · exact .inr (.inr (.inr (v.low low)))
  by_cases sg:Safe.Seven.Single (b+η*J)
  · exact .inl sg
  obtain ⟨u,f,zs⟩:=v.split (by omega) (by omega) sg
  by_cases nz : b+η*f=0
  · exact .inr (.inl (zs.flat nz))
  obtain ⟨q,oq,eqQ,eqD⟩:=zs.mkQ nz
  have su:=zs.bounded_u nz
  by_cases hi : cost w<s
  · obtain ⟨rfl,ea⟩:=zs.collapse su hi oq eqQ eqD
    exact .inr (.inr (.inl (zs.star eqQ ea)))
  have := zs.first
  have := zs.topShift
  unfold cost at hi
  exact .inr (.inr (.inr ⟨zs.medium su,by unfold cost;omega,by unfold cost;omega,
    by unfold cost;omega⟩))

#print axioms Scene.classify
end Safe.US

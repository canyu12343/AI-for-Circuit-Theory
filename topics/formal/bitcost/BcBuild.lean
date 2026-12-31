import BcFamily
namespace WordBits
set_option maxHeartbeats 1200000
variable {a w i k:Nat} {g:Net} {c:Cell}

theorem direct_ok (h:2≤i) : (direct i).ok := by
  have :=large h
  exact ⟨.inl ⟨by simpa [direct] using (show 0<i by omega),rfl⟩,by change 0<M i;omega,odd (by omega),by
    simp [direct,Op.apply,M]⟩

theorem extend_ok (h:2≤i) : (extend i).ok := by
  have:=large (show 2≤i+2 by omega)
  exact ⟨.inl ⟨by simpa [extend] using (show 0<i by omega),rfl⟩,
    by change 0<M (i+2);omega,odd (by omega),by
      simp only [extend,Op.apply,M,Int.pow_add];omega⟩

theorem insert (f:Fits g w) (h:c.z<2^w ∧ c.p≤w ∧ c.r≤w ∧
    2^c.p*c.x<2^(w+1) ∧ 2^c.r*c.z<2^(w+1)) : Fits (c::g) w := by
  intro d m
  rcases List.mem_cons.mp m with rfl|t
  · exact h
  exact f _ t

theorem inside (h:i≤w) : M i<2^w:=by have:=up h;rw [M];omega

theorem direct_fits (f:Fits g w) (h:i≤w) : Fits (direct i::g) w := by
  apply insert f
  have :=up h
  have :=pos w
  simp only [direct,M,Int.pow_zero,Int.one_mul,Int.mul_one,Int.pow_succ]
  omega

theorem extend_fits (f:Fits g w) (h:i+2≤w) : Fits (extend i::g) w := by
  apply insert f
  have e:=up h
  have :=pos w
  have :=pos i
  rw [Int.pow_add] at e
  simp only [extend,M,Int.pow_zero,Int.one_mul,Int.pow_succ]
  omega

theorem seed (h:2≤w) : Legal [helper] ∧ Fits [helper] w:=by
  refine ⟨.step .base (by decide) (by decide) (by unfold Cell.ok;decide +kernel),insert (by simp [Fits]) ?_⟩
  have:=up h
  simp only [helper,Int.pow_succ];omega

theorem build_short (h:4≤a) (b:a+2*k≤w+2) : Legal (short a k) ∧ labels (short a k)=targets a k ∧
    Fits (short a k) w ∧ (short a k).length=k := by
  induction k with
  | zero=>exact ⟨.base,rfl,by simp [short,Fits],rfl⟩
  | succ k ih=>
    obtain ⟨g,e,f,z⟩:=ih (by omega)
    rw [short,targets]
    exact ⟨.step g List.mem_cons_self List.mem_cons_self (direct_ok (by omega)),
      congrArg (fun t=>M (a+2*k)::t) e,direct_fits f (by omega),by simp [z]⟩

theorem build_long (h:4≤a) (b:a+2*k≤w+2) : Legal (long a k) ∧ labels (long a k)=targets a k++[3] ∧
    Fits (long a k) w ∧ (long a k).length=k+1 := by
  induction k with
  | zero=>exact ⟨(seed (w:=w) (by omega)).1,rfl,(seed (by omega)).2,rfl⟩
  | succ k ih=>
    obtain ⟨g,e,f,z⟩:=ih (by omega)
    cases k with
    | zero=>
      exact ⟨.step g List.mem_cons_self List.mem_cons_self (direct_ok (by omega)),
        rfl,direct_fits f (by omega),rfl⟩
    | succ k=>
      have hx:3∈1::labels (long a (k+1)):=by simp [e]
      have hy:M (a+2*k)∈1::labels (long a (k+1)):=by rw [e,targets];simp
      rw [long,targets]
      refine ⟨.step g hx hy (extend_ok (by omega)),?_,extend_fits f (by omega),by simp [z]⟩
      rw [List.cons_append,show a+2*(k+1)=a+2*k+2 by omega]
      exact congrArg (fun t=>M (a+2*k+2)::t) e

theorem both (h:4≤a) (b:a+2*k≤w+2) :
    (Solves (short a k) (targets a k) ∧ Fits (short a k) w ∧ (short a k).length=k) ∧
    (Solves (long a k) (targets a k) ∧ Fits (long a k) w ∧ (long a k).length=k+1) := by
  obtain ⟨c,e,f,l⟩:=build_short h b
  obtain ⟨d,u,g,s⟩:=build_long h b
  refine ⟨⟨⟨c,?_⟩,f,l⟩,⟨⟨d,?_⟩,g,s⟩⟩ <;> intro t m
  · rw [e];exact List.mem_cons_of_mem _ m
  rw [u];exact List.mem_cons_of_mem _ (List.mem_append_left _ m)

#print axioms both
end WordBits

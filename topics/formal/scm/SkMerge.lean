import SkPlus
namespace Single.Plus

structure Piece where
  base : Nat
  val : Int

def Piece.mass (u : Piece) := dot u.base * u.val
def total (s : List Piece) := (s.map Piece.mass).sum
def AtZero (s : List Piece) := ∃ u ∈ s, u.base = 0

variable {n j : Nat} {c : Circuit n} {x y : Piece}

theorem merge_le (hc : Synchronous c) (hx : Ready c j x.val)
    (hy : Ready c j y.val) (h : x.base ≤ y.base) :
    ∃ d : Circuit (n+1), Synchronous d ∧ Extends c d ∧
      ∃ z : Piece, Ready d (j+1) z.val ∧ z.mass = x.mass + y.mass ∧
        (x.base = 0 ∨ y.base = 0 → z.base = 0) := by
  obtain ⟨d,hd,e,a⟩ := step hc hy hx (y.base - x.base)
  refine ⟨d,hd,e,⟨x.base,_⟩,a,?_,?_⟩
  · have mul : dot x.base * dot (y.base - x.base) = dot y.base := by
      rw [← Dyadic.dot_add,Nat.add_sub_of_le h]
    simp only [Piece.mass,Int.mul_add,←Int.mul_assoc,mul]
    omega
  · change _ → x.base = 0
    omega

theorem merge (hc : Synchronous c) (hx : Ready c j x.val)
    (hy : Ready c j y.val) :
    ∃ d : Circuit (n+1), Synchronous d ∧ Extends c d ∧
      ∃ z : Piece, Ready d (j+1) z.val ∧ z.mass = x.mass + y.mass ∧
        (x.base = 0 ∨ y.base = 0 → z.base = 0) := by
  rcases Nat.le_total x.base y.base with h | h
  · exact merge_le hc hx hy h
  · obtain ⟨d,hd,e,z,r,s,t⟩ := merge_le hc hy hx h
    exact ⟨d,hd,e,z,r,s.trans (Int.add_comm _ _),fun a => t a.symm⟩

theorem bisect {xs : List Piece} {k : Nat} (h : xs.length = 2^(k+1)) :
    ∃ l r : List Piece, xs = l ++ r ∧ l.length = 2^k ∧ r.length = 2^k := by
  rw [Nat.pow_succ] at h
  refine ⟨xs.take (2^k),xs.drop (2^k),(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.length_take]
    omega
  · rw [List.length_drop]
    omega

/-- An entire balanced tree of additions above shifted, level-j occurrences. -/
theorem balanced {k : Nat} {xs : List Piece}
    (h : xs.length = 2^k) (hc : Synchronous c)
    (use : ∀ x ∈ xs, Ready c j x.val) :
    ∃ m : Nat, m+1 = n + xs.length ∧ ∃ d : Circuit m, Synchronous d ∧ Extends c d ∧
      ∃ z : Piece, Ready d (j+k) z.val ∧ z.mass = total xs ∧
        (AtZero xs → z.base = 0) := by
  induction k generalizing n xs with
  | zero =>
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp h
    refine ⟨n,rfl,c,hc,(fun _ _ h => h),u,use _ List.mem_cons_self,?_,?_⟩
    · simp [total]
    · simp [AtZero]
  | succ k ih =>
    obtain ⟨l,r,rfl,ll,lr⟩ := bisect h
    obtain ⟨a,la,p,hp,cp,u,hu,t1,o1⟩ := ih ll hc
      (fun _ m => use _ (List.mem_append_left _ m))
    obtain ⟨b,lb,s,hs,ps,v,hv,t2,o2⟩ := ih lr hp
      (fun _ m => cp _ _ (use _ (List.mem_append_right _ m)))
    obtain ⟨d,hd,sd,z,w,t,o⟩ := merge (x:=u) (y:=v) hs (ps _ _ hu) hv
    refine ⟨b+1,?_,d,hd,(cp.next ps).next sd,z,w,?_,?_⟩
    · rw [List.length_append]
      omega
    · simp only [t,t1,t2,total,List.map_append,List.sum_append]
    · rintro ⟨i,m,hi⟩
      apply o
      rcases List.mem_append.mp m with ml | mr
      · exact Or.inl (o1 ⟨i,ml,hi⟩)
      · exact Or.inr (o2 ⟨i,mr,hi⟩)

#print axioms balanced
end Single.Plus

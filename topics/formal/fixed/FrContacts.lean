import Std

/-!
The pure contact-graph obstruction for the six-term argument.
The arithmetic argument supplies colours, addresses, and short-cycle conservation.
No order, enumeration, computable equality, or finiteness class on vertices is assumed.
-/
namespace Fixed.Four

/-- Cardinality at most n. Non-repeating lists give a convenient interface to finite groups. -/
def AtMost (V : Type) (n : Nat) : Prop := ∀ l : List V, l.Nodup → l.length ≤ n

/-- A simple undirected graph with a letter and an address at each end of every edge.
Only three- and four-cycles on distinct vertices have a conservation requirement.
The hypotheses do not require distinct addresses on all edges at a vertex. -/
structure Contacts (V : Type) where
  edge : V → V → Prop
  addr : V → V → Int
  color : V → Fin 3
  rev : ∀ {x y}, edge x y → edge y x
  ne : ∀ {x y}, edge x y → x ≠ y
  site : ∀ {x y u v}, edge x y → edge u v → addr x y = addr u v → color x = color u
  triangle : ∀ {x y z}, edge x y → edge y z → edge z x →
    [addr x y, addr y z, addr z x].Perm [addr y x, addr z y, addr x z]
  square : ∀ {x y u z}, edge x y → edge y u → edge u z → edge z x →
    x ≠ u → y ≠ z →
    [addr x y, addr y u, addr u z, addr z x].Perm [addr y x, addr u y, addr z u, addr x z]

namespace Contacts
variable {V : Type} (G : Contacts V)

/-- Three neighbours in a designated class touching distinct addresses at x. -/
def ThreeAt (x : V) (P : V → Prop) : Prop :=
  ∃ a b c, G.edge x a ∧ G.edge x b ∧ G.edge x c ∧
    G.addr x a ≠ G.addr x b ∧ G.addr x a ≠ G.addr x c ∧ G.addr x b ≠ G.addr x c ∧
    P a ∧ P b ∧ P c

/-- Every vertex has three differently addressed neighbours. -/
def Covered : Prop := ∀ x, G.ThreeAt x (fun _ => True)

/-- In a singleton group the three contacts can be required to have opposite sign. -/
def Opposite (sign : V → Bool) : Prop :=
  ∀ x, G.ThreeAt x (fun y => sign x ≠ sign y)

/-- All three letters occur. -/
def ThreeColors : Prop := ∀ i, ∃ x, G.color x = i

private theorem tri {x y z : V} (xy : G.edge x y) (yz : G.edge y z)
    (zx : G.edge z x) (a : G.addr x y ≠ G.addr x z) :
    G.color x = G.color y ∨ G.color x = G.color z := by
  have h := (G.triangle xy yz zx).mem_iff.mp List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact .inl (G.site xy (G.rev xy) h)
  · exact .inr (G.site xy (G.rev yz) h)
  · exact False.elim (a h)

private theorem quad {x y u z : V} (xy : G.edge x y) (yu : G.edge y u)
    (uz : G.edge u z) (zx : G.edge z x) (xu : x ≠ u)
    (a : G.addr x y ≠ G.addr x z) :
    G.color x = G.color y ∨ G.color x = G.color u ∨ G.color x = G.color z := by
  have yz : y ≠ z := fun h => a (congrArg (G.addr x) h)
  have h := (G.square xy yu uz zx xu yz).mem_iff.mp List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact .inl (G.site xy (G.rev xy) h)
  · exact .inr (.inl (G.site xy (G.rev yu) h))
  · exact .inr (.inr (G.site xy (G.rev uz) h))
  · exact False.elim (a h)

/-- Keep two neighbours despite excluding an arbitrary vertex. -/
private theorem two {x : V} {P : V → Prop} (h : G.ThreeAt x P) (z : V) :
    ∃ a b, G.edge x a ∧ G.edge x b ∧ G.addr x a ≠ G.addr x b ∧
      a ≠ z ∧ b ≠ z ∧ P a ∧ P b := by
  obtain ⟨a,b,c,e,f,g,ab,ac,bc,pa,pb,pc⟩ := h
  by_cases az : a = z
  · subst z
    exact ⟨b,c,f,g,bc,fun q => ab (congrArg (G.addr x) q.symm),
                      fun q => ac (congrArg (G.addr x) q.symm),pb,pc⟩
  by_cases bz : b = z
  · subst z
    exact ⟨a,c,e,g,ac,az,fun q => bc (congrArg (G.addr x) q.symm),pa,pc⟩
  exact ⟨a,b,e,f,ab,az,bz,pa,pb⟩

private theorem one {x : V} {P : V → Prop} (h : G.ThreeAt x P) (y z : V) :
    ∃ a, G.edge x a ∧ a ≠ y ∧ a ≠ z ∧ P a := by
  obtain ⟨a,b,e,f,ab,ay,by',pa,pb⟩ := G.two h y
  by_cases az : a = z
  · subst z
    exact ⟨b,f,by',fun q => ab (congrArg (G.addr x) q.symm),pb⟩
  exact ⟨a,e,ay,az,pa⟩

/-- Following two edges through distinct addresses at x always finds an additional
vertex of its colour if at most five groups remain. -/
private theorem second (bound : AtMost V 5) (cov : G.Covered) (x : V) :
    ∃ y, y ≠ x ∧ G.color x = G.color y := by
  obtain ⟨a,b,xa,xb,ab,ax,bx,_,_⟩ := G.two (cov x) x
  by_cases e : G.edge a b
  · rcases G.tri xa e (G.rev xb) ab with h | h
    · exact ⟨a,ax,h⟩
    · exact ⟨b,bx,h⟩
  obtain ⟨u,v,au,av,uv,ux,vx,_,_⟩ := G.two (cov a) x
  obtain ⟨t,bt,tx,ta,_⟩ := G.one (cov b) x a
  have ab' : a ≠ b := fun h => ab (congrArg (G.addr x) h)
  have uv' : u ≠ v := fun h => uv (congrArg (G.addr a) h)
  have hit : G.edge a t := by
    by_cases tu : t = u
    · exact tu.symm ▸ au
    by_cases tv : t = v
    · exact tv.symm ▸ av
    have au' := G.ne au
    have av' := G.ne av
    have bt' := G.ne bt
    have ub : u ≠ b := fun h => e (h ▸ au)
    have vb : v ≠ b := fun h => e (h ▸ av)
    have impossible := bound [x,a,b,u,v,t] (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or]
      grind)
    exact False.elim (by simp at impossible)
  rcases G.quad xa hit (G.rev bt) (G.rev xb) (Ne.symm tx) ab with h | h | h
  · exact ⟨a,ax,h⟩
  · exact ⟨t,tx,h⟩
  · exact ⟨b,bx,h⟩

/-- Four or five groups after the deletion step, including one group with more than
one occurrence. No use of the signs of the aggregate coefficients. -/
theorem noFive (bound : AtMost V 5) (cov : G.Covered) (all : G.ThreeColors) : False := by
  obtain ⟨a,ha⟩ := all 0
  obtain ⟨b,hb⟩ := all 1
  obtain ⟨c,hc⟩ := all 2
  obtain ⟨u,ua,hu⟩ := G.second bound cov a
  obtain ⟨v,vb,hv⟩ := G.second bound cov b
  obtain ⟨w,wc,hw⟩ := G.second bound cov c
  have impossible := bound [a,u,b,v,c,w] (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or]
    grind (splits := 32))
  simp at impossible

private theorem distinct {x a b c : V} (ab : G.addr x a ≠ G.addr x b)
    (ac : G.addr x a ≠ G.addr x c) (bc : G.addr x b ≠ G.addr x c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨fun h => ab (congrArg (G.addr x) h), fun h => ac (congrArg (G.addr x) h),
    fun h => bc (congrArg (G.addr x) h)⟩

private theorem same {a b c : Bool} (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem six {s : V → Bool} (opp : G.Opposite s) {x y : V} (xy : s x ≠ s y) :
    ∃ a b c d e f, [a,b,c,d,e,f].Nodup ∧ G.edge x a ∧ G.edge x b ∧ G.edge x c ∧
      s d = s x ∧ s e = s x ∧ s f = s x := by
  obtain ⟨a,b,c,xa,xb,xc,ab,ac,bc,sa,sb,sc⟩ := opp x
  obtain ⟨d,e,f,_,_,_,de,df,ef,sd,se,sf⟩ := opp y
  obtain ⟨hab,hac,hbc⟩ := G.distinct ab ac bc
  obtain ⟨hde,hdf,hef⟩ := G.distinct de df ef
  have dx := same sd (Ne.symm xy)
  have ex := same se (Ne.symm xy)
  have fx := same sf (Ne.symm xy)
  refine ⟨a,b,c,d,e,f,?_,xa,xb,xc,dx,ex,fx⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or]
  grind (splits := 32)

/-- If a prior same-letter cancellation left fewer than six singleton groups then
the opposite-sign contacts are impossible, irrespective of the surviving letters. -/
theorem noShort {s : V → Bool} (x : V) (bound : AtMost V 5) (opp : G.Opposite s) : False := by
  obtain ⟨y,_,_,_,xy⟩ := G.one (opp x) x x
  obtain ⟨a,b,c,d,e,f,h,_⟩ := G.six opp xy
  have impossible := bound _ h
  simp at impossible

private theorem across {s : V → Bool} (bound : AtMost V 6)
    (opp : G.Opposite s) {x y : V} (xy : s x ≠ s y) : G.edge x y := by
  obtain ⟨a,b,c,d,e,f,h,xa,xb,xc,dx,ex,fx⟩ := G.six opp xy
  by_cases mem : y ∈ [a,b,c,d,e,f]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    grind
  have impossible := bound (y :: [a,b,c,d,e,f]) (List.nodup_cons.mpr ⟨mem,h⟩)
  simp at impossible

/-- An opposite-sign four-cycle can pass through x while avoiding one more vertex. -/
private theorem third {s : V → Bool} (bound : AtMost V 6) (opp : G.Opposite s) (x z : V) :
    ∃ y, y ≠ x ∧ y ≠ z ∧ G.color x = G.color y := by
  obtain ⟨a,b,xa,xb,ab,az,bz,sa,sb⟩ := G.two (opp x) z
  obtain ⟨u,au,ux,uz,su⟩ := G.one (opp a) x z
  have ub := G.across bound opp (show s u ≠ s b by
    rw [same su (Ne.symm sa)]
    exact sb)
  rcases G.quad xa au ub (G.rev xb) (Ne.symm ux) ab with h | h | h
  · exact ⟨a,Ne.symm (G.ne xa),az,h⟩
  · exact ⟨u,ux,uz,h⟩
  · exact ⟨b,Ne.symm (G.ne xb),bz,h⟩

/-- Six or fewer singleton groups. A signed obstruction using only four-cycles. -/
theorem noSix {s : V → Bool} (bound : AtMost V 6) (opp : G.Opposite s)
    (all : G.ThreeColors) : False := by
  obtain ⟨a,ha⟩ := all 0
  obtain ⟨b,hb⟩ := all 1
  obtain ⟨c,hc⟩ := all 2
  obtain ⟨u,ua,_,hu⟩ := G.third bound opp a a
  obtain ⟨t,ta,tu,ht⟩ := G.third bound opp a u
  obtain ⟨v,vb,_,hv⟩ := G.third bound opp b b
  obtain ⟨w,wc,_,hw⟩ := G.third bound opp c c
  have impossible := bound [a,u,t,b,v,c,w] (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or]
    grind (splits := 32))
  simp at impossible

end Contacts
end Fixed.Four

#print axioms Fixed.Four.Contacts.noFive
#print axioms Fixed.Four.Contacts.noShort
#print axioms Fixed.Four.Contacts.noSix

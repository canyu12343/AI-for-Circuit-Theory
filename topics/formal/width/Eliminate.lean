import Potentials
/- Elimination of two target-specific shifts. Retain the equations of the
finite universal system, which contains all needed circuit equations. -/
namespace Safe.Block
open Group

variable {ι α : Type}

def dot : List ι → (ι → Int) → (ι → Int) → Int
  | [],_,_ => 0
  | i::is,a,x => a i * x i + dot is a x

def diff (a b : ι → Int) (i : ι) := a i - b i

theorem dot_diff (dom : List ι) (a b x : ι → Int) :
    dot dom (diff a b) x = dot dom a x - dot dom b x := by
  induction dom with
  | nil => simp [dot]
  | cons i is ih =>
    rw [dot,dot,dot,ih,diff,Int.sub_mul]
    omega

def Preserve (dom : List ι) (D : Nat) (x x' : ι → Int) :=
  ∀ a : ι → Int, (∀ i, -2 ≤ a i ∧ a i ≤ 2) →
    -3*(D:Int) ≤ dot dom a x → dot dom a x ≤ 3*(D:Int) →
    dot dom a x'=dot dom a x

def Paths (l : List α) (g : α → Group) (d : α → ι → Int) :=
  ∀ t∈l, ∀ i, 0≤d t i ∧ d t i≤1 ∧ (g t=root → d t i=0)

def expo (dom : List ι) (g : α → Group) (d : α → ι → Int)
    (x : ι → Int) (δ : Group → Int) (a : α) :=
  dot dom (d a) x + δ (g a)

/-- An edge from i to j labelled u demands δ' j - δ' i = u. -/
def Link (l : List α) (D : Nat) (dom : List ι) (g : α → Group) (d : α → ι → Int)
    (p : α → Int) (x' : ι → Int) (i j : Group) (u : Int) :=
  ∃ a∈l, ∃ b∈l, g a=i ∧ g b=j ∧
    -(D:Int) ≤ p b-p a ∧ p b-p a ≤ D ∧
    u=p b-p a-(dot dom (d b) x'-dot dom (d a) x')

variable {l : List α} {D : Nat} {dom : List ι} {g : α → Group} {d : α → ι → Int}
         {δ : Group → Int} {x x' : ι → Int}

theorem Link.rev {p : α → Int} {i j : Group} {u : Int}
    (e : Link l D dom g d p x' i j u) : Link l D dom g d p x' j i (-u) := by
  obtain ⟨a,ha,b,hb,ga,gb,lo,hi,eq⟩ := e
  exact ⟨b,hb,a,ha,gb,ga,by omega,by omega,by omega⟩

theorem Link.same (paths : Paths l g d) (small : Preserve dom D x x')
    {i j : Group} {u v : Int}
    (e : Link l D dom g d (expo dom g d x δ) x' i j u)
    (f : Link l D dom g d (expo dom g d x δ) x' i j v) : u=v := by
  obtain ⟨a,ha,b,hb,ga,gb,lo,hi,eq⟩ := e
  obtain ⟨s,hs,t,ht,gs,gt,lo',hi',eq'⟩ := f
  let row := diff (diff (d b) (d a)) (diff (d t) (d s))
  have ok : ∀ k, -2 ≤ row k ∧ row k ≤ 2 := by
    intro k
    have ba := paths a ha k
    have bb := paths b hb k
    have bs := paths s hs k
    have bt := paths t ht k
    simp only [row,diff]
    omega
  simp only [expo,ga,gb,gs,gt] at lo hi eq lo' hi' eq'
  have keep := small row ok
  simp only [row,dot_diff] at keep
  have := keep (by omega) (by omega)
  omega

theorem Link.triangle (paths : Paths l g d) (small : Preserve dom D x x')
    {u v w : Int}
    (e : Link l D dom g d (expo dom g d x δ) x' root left u)
    (f : Link l D dom g d (expo dom g d x δ) x' left right v)
    (z : Link l D dom g d (expo dom g d x δ) x' root right w) : u+v=w := by
  obtain ⟨a,ha,b,hb,ga,gb,lo,hi,eq⟩ := e
  obtain ⟨s,hs,t,ht,gs,gt,lo',hi',eq'⟩ := f
  obtain ⟨m,hm,n,hn,gm,gn,lo'',hi'',eq''⟩ := z
  let row := diff (diff (diff (d b) (d a)) (diff (d s) (d t))) (diff (d n) (d m))
  have ok : ∀ k, -2 ≤ row k ∧ row k ≤ 2 := by
    intro k
    have ba := (paths a ha k).2.2 ga
    have bb := paths b hb k
    have bs := paths s hs k
    have bt := paths t ht k
    have bm := (paths m hm k).2.2 gm
    have bn := paths n hn k
    simp only [row,diff]
    omega
  simp only [expo,ga,gb,gs,gt,gm,gn] at lo hi eq lo' hi' eq' lo'' hi'' eq''
  have keep := small row ok
  simp only [row,dot_diff] at keep
  have := keep (by omega) (by omega)
  omega

theorem eliminate (paths : Paths l g d) (small : Preserve dom D x x')
    (δ : Group → Int) :
    ∃ δ' : Group → Int, δ' root=0 ∧
      Close D (expo dom g d x δ) (expo dom g d x' δ') l := by
  obtain ⟨δ',zero,ok⟩ := potentials (Link l D dom g d (expo dom g d x δ) x')
      Link.rev (Link.same paths small) (Link.triangle paths small)
  refine ⟨δ',zero,?_⟩
  intro a ha b hb lo hi
  have eq := ok (g a) (g b) _ ⟨a,ha,b,hb,rfl,rfl,lo,hi,rfl⟩
  unfold expo at eq ⊢
  omega

/-- For any integer reassignment satisfying the universal small-row
equations, two private shifts can be chosen so the entire target relation
remains exact. There is no condition on the new private shifts. -/
theorem target {w h : Nat} {c : α → Int}
    (hc : ∀ t∈l, -(2:Int)^w < c t ∧ c t < 2^w)
    (len : l.length≤2^(h+1)+1) (paths : Paths l g d)
    (small : Preserve dom (w+h) x x') (z : Zero c (expo dom g d x δ) l) :
    ∃ δ' : Group → Int, δ' root=0 ∧ Zero c (expo dom g d x' δ') l := by
  obtain ⟨δ',zero,ok⟩ := eliminate paths small δ
  exact ⟨δ',zero,preserveZ hc len z ok⟩

#print axioms target
end Safe.Block

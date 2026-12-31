import CyclicSharperAt

/-!
The bank contains all target values from the start. Adding a helper
can add only its own shift to the set of possible valuations.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
open Gap
variable {N M L h k : Nat} {u : Vec Nat} {s x y z : Int} {T l : V} {P : Int → PolyZ}

def bank (T l : V) := 1::(T++l)

def Stable (N L : Nat) (u : Vec Nat) (h : Nat) (T l : V) :=
  ∀ x∈bank T l, ∀ y∈bank T l, ∀ a b : Mult,
    Plain N L u h ((a.sign:Rat)*x + (b.sign:Rat)*y)

theorem old_mem (T : V) (hx : x∈1::l) : x∈bank T l := by
  simp only [bank,List.mem_cons,List.mem_append] at *
  grind only

theorem target_mem (l : V) (hx : x∈T) : x∈bank T l := by
  simp only [bank,List.mem_cons,List.mem_append]
  grind only

private theorem begin_value (model : Table P T N M) (m : 1≤M)
    (hx : x∈bank T []) : ∃ p, Height p M ∧ atN p N=(x:Rat) := by
  simp only [bank,List.append_nil,List.mem_cons] at hx
  rcases hx with rfl|t
  · exact ⟨oneZ,by simp [Height,oneZ]; exact m,by simp [oneZ,atN,evalPow,sigma,Rat.add_zero]⟩
  exact ⟨P x,model.2 _ t⟩

theorem Stable.base (model : Table P T N M) (u : Vec Nat) (m : 1≤M) (nn : L<N)
    (cap : M+M < 2^(L+1)) : Stable N L u 0 T [] := by
  intro x hx y hy a b
  obtain ⟨p,hp,ep⟩ := begin_value model m hx
  obtain ⟨q,hq,eq⟩ := begin_value model m hy
  have vp : val [] N u (neutral p) = (x:Rat) := (neutral_val ..).trans ep
  have vq : val [] N u (neutral q) = (y:Rat) := (neutral_val ..).trans eq
  have sp := neutral_paths [] u 0 hp nn
  have sq := neutral_paths [] u 0 hq nn
  let n := a.sign*x+b.sign*y
  have ev : (a.sign:Rat)*x+(b.sign:Rat)*y=(n:Rat) := by
    unfold n
    rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul]
  rw [ev]
  by_cases zero : n=0
  · left
    rw [zero,Rat.intCast_zero]
  obtain ⟨s,odd⟩ := At.integer n zero
  refine .inr ⟨s,.inr ?_,odd⟩
  obtain ⟨v,hv,e⟩ := odd
  let w := bumpRow (neutral p) a none ++ bumpRow (neutral q) b none
  have f : ShiftAt [] none := by intro i he; cases he
  have light : ∀ j, window L w Slot.a (index [] N 0 u) j < 2^(L+1) := by
    intro j
    unfold w
    rw [window_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (sp.charge _ f List.nodup_nil 0 _)
      (sq.charge _ f List.nodup_nil 0 _)) cap
  have ev' : evalPow w Slot.a (index [] N 0 u) = tw s * (v:Rat) := by
    unfold w
    rw [evalPow_append,sp.raw.shift_eval _ f List.nodup_nil,
      sq.raw.shift_eval _ f List.nodup_nil,vp,vq,← e,← ev]
    simp [Mult.rat,pick]
  obtain ⟨i,_,lo,hi⟩ := odd_near light hv ev'
  exact ⟨i.c,by simpa [index,affine,dot] using lo,by simpa [index,affine,dot] using hi⟩

def Shifted (y z s : Int) := ∃ (t : Rat) (a : Mult), At t s ∧ (z:Rat)=t+(a.sign:Rat)*y

private theorem sign_odd (x : Mult) (h : IsOdd z) : IsOdd (x.sign*z) := by
  rcases x.unit with a|a
  · rw [a,Int.one_mul]
    exact h
  rw [a,Int.neg_one_mul]
  exact h.neg

theorem shape (ox : IsOdd x) (oy : IsOdd y) (oz : IsOdd z) (g : StepAt x y z s) :
    Shifted y z s ∨ Shifted x z s ∨
    ∃ a b : Mult, At ((a.sign:Rat)*x + (b.sign:Rat)*y) (-s) := by
  obtain ⟨a,b,e⟩ := g
  rcases a.bit with ha|ha <;> rcases b.bit with hb|hb
  · have w : a.sign*x + b.sign*y = z := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul]
      simpa [Mult.rat,ha,hb] using e
    obtain ⟨t,et⟩ := sign_odd a ox
    obtain ⟨v,ev⟩ := sign_odd b oy
    obtain ⟨r,er⟩ := oz
    omega
  · refine .inr (.inl ⟨_,a,At.shift b hb oy s,?_⟩)
    rw [← e,Rat.add_comm]
    simp only [Mult.rat,ha,Int.zero_mul,tw_zero,Rat.mul_one]
  · refine .inl ⟨_,b,At.shift a ha ox s,?_⟩
    rw [← e]
    simp only [Mult.rat,hb,Int.zero_mul,tw_zero,Rat.mul_one]
  refine .inr (.inr ⟨a,b,z,oz,?_⟩)
  rw [← e]
  have p : tw (-s)*tw s = 1 := by rw [← tw_add,show -s + s = 0 by omega,tw_zero]
  simp only [Mult.rat,ha,hb,Int.one_mul]
  grind only


private theorem shifted_source (p : Stable N L u h T l)
    (hy : y∈bank T l) (hz : z∈bank T l) (d : Shifted y z s) : Source N L u h s := by
  obtain ⟨t,a,v,eq⟩ := d
  apply (p _ hz _ hy minus a).source
  have e : ((minus.sign:Rat)*z + (a.sign:Rat)*y) = -t := by
    rw [eq]
    simp only [minus,Rat.intCast_neg,Rat.intCast_one]
    grind only
  rw [e]
  exact v.neg

theorem Stable.output (p : Stable N L u h T l) (hx : x∈1::l) (hy : y∈1::l)
    (hz : z∈T) (ox : IsOdd x) (oy : IsOdd y) (oz : IsOdd z) (g : StepAt x y z s) :
    Source N L u h s ∨ Source N L u h (-s) := by
  rcases shape ox oy oz g with first|second|⟨a,b,v⟩
  · exact .inl (shifted_source p (old_mem _ hy) (target_mem _ hz) first)
  · exact .inl (shifted_source p (old_mem _ hx) (target_mem _ hz) second)
  exact .inr ((p _ (old_mem _ hx) _ (old_mem _ hy) a b).source v)

theorem Stable.target (p : Stable N L u h T l) (hz : z∈T) : Stable N L u h T (z::l) := by
  have sub : bank T (z::l) ⊆ bank T l := by
    intro t ht
    simp only [bank,List.mem_cons,List.mem_append] at ht ⊢
    grind only
  exact fun x hx y hy => p x (sub hx) y (sub hy)

private def times (a b : Mult) : Mult := ⟨a.sign*b.sign,0,by
  rcases a.unit with e|e <;> rcases b.unit with f|f <;> rw [e,f] <;> decide,
  .inl rfl⟩

private theorem stable_one (p : Stable N L u h T l)
    (hy : y∈bank T l) (oz : IsOdd z) (pos : 0<L)
    (fresh : ¬Source N L u h (u h)) (sh : Shifted y z (u h)) : Stable N L u (h+1) T (z::l) := by
  obtain ⟨t,c,v,eq⟩ := sh
  have add : ∀ w∈bank T l, ∀ a b : Mult,
      Plain N L u (h+1) ((a.sign:Rat)*z+(b.sign:Rat)*w) := by
    intro w hw a b
    have old := p _ hy _ hw (times a c) b
    have new := old.new (v.sign a) fresh
    rw [eq,Rat.mul_add,Rat.add_assoc,← Rat.mul_assoc,← Rat.intCast_mul]
    exact new
  have orMem : ∀ i∈bank T (z::l), i=z ∨ i∈bank T l := by
    intro i hi
    simp only [bank,List.mem_cons,List.mem_append] at hi ⊢
    grind only
  intro i hi j hj a b
  rcases orMem _ hi with rfl|mem <;> rcases orMem _ hj with e|mem'
  · subst j
    exact Plain.twice _ _ _ pos oz a b
  · exact add _ mem' a b
  · subst j
    rw [Rat.add_comm]
    exact add _ mem b a
  · exact (p _ mem _ mem' a b).mono (by omega)

theorem stable_plan (p : Plan T u l) (odd : ∀ x∈l, IsOdd x) (model : Table P T N M)
    (m : 1≤M) (nn : L<N) (pos : 0<L) (cap : M+M < 2^(L+1))
    (le : (Extra T l).length≤k) (clean : ¬Sparse (List.range k) N L u) :
    Stable N L u (Extra T l).length T l := by
  induction p with
  | base => exact Stable.base model u m nn cap
  | @push l a b x s _ ha hb g _ sel ih =>
    rw [count_earlier] at le ⊢
    have old : ∀ t∈l, IsOdd t := fun t ht => odd t (List.mem_cons_of_mem _ ht)
    have good : ∀ t∈1::l, IsOdd t := List.forall_mem_cons.mpr ⟨one_odd,old⟩
    have st := ih old (by omega)
    by_cases mem : x∈T
    · rw [ite_eq_left mem,Nat.add_zero]
      exact st.target mem
    rw [ite_eq_right mem] at le ⊢
    have no := source_excludes clean le
    rw [sel mem] at g
    have oz := odd x List.mem_cons_self
    rcases shape (good a ha) (good b hb) oz g with first|second|⟨c,d,v⟩
    · exact stable_one st (old_mem _ hb) oz pos no.1 first
    · exact stable_one st (old_mem _ ha) oz pos no.1 second
    exact False.elim (no.2 ((st _ (old_mem _ ha) _ (old_mem _ hb) c d).source v))

end Breakpoint.Sharper

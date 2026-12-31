import CyclicSharperStable
import FsGlue

/- A prescribed output is a member of the initial valuation table,
   even though it is not free in the actual circuit. Some paid
   displacement must therefore satisfy a unit sparse relation. -/
namespace FiniteShift.Pivot
open Breakpoint Breakpoint.Tight Breakpoint.Sharper RootThree Gap Tiny
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
variable {N M L h k : Nat} {u : Vec Nat} {s x y z : Int} {B T l : V}

def Thin (r : List Nat) (N L : Nat) (u : Vec Nat) : Prop :=
  ∃ (a : Vec Nat) (c : Int), (∀ j∈r,(a j).natAbs ≤ 1) ∧
    (∃ j∈r,a j≠0) ∧ (lin r N u a c).natAbs ≤ L ∧
    (lin r N u a c).natAbs + weight a r * L ≤ 2*L

private theorem single (m : h<k) (c : Int) (near : ((N:Int)*c+u h).natAbs ≤ L) :
    Thin (List.range k) N L u := by
  have e : lin (List.range k) N u (axis h) c = (N:Int)*c+u h := by
    rw [lin,dot_axis u m]
  refine ⟨axis h,c,fun j _ => by have := axis_range h j; omega,
    ⟨h,List.mem_range.mpr m,by simp [axis]⟩,by omega,?_⟩
  rw [weight_axis _ List.nodup_range,ite_eq_left (List.mem_range.mpr m),Nat.one_mul]
  omega

private theorem pair (N L : Nat) {j : Nat} (m : h<k) (le : j<h)
    (eq : u h=u j ∨ -u h=u j) : Thin (List.range k) N L u := by
  have x := List.mem_range.mpr m
  have lt := Nat.lt_trans le m
  have y := List.mem_range.mpr lt
  have z := weight_pair (axis h) (axis j) (List.range k)
  rw [weight_axis _ List.nodup_range,weight_axis _ List.nodup_range,
      ite_eq_left x,ite_eq_left y] at z
  have rows : ∃ a, (∀ i, (a i).natAbs ≤ 1) ∧ a h ≠ 0 ∧
      dot (List.range k) a u=0 ∧ weight a (List.range k) ≤ 2 := by
    rcases eq with e|e
    · refine ⟨fun i => axis h i-axis j i,?_,?_,?_,z.2⟩
      · intro i
        dsimp only
        have := axis_range h i
        have := axis_range j i
        omega
      · simp [axis,Nat.ne_of_gt le]
      · rw [dot_fsub,dot_axis u m,dot_axis u lt,e,Int.sub_self]
    · refine ⟨fun i => axis h i+axis j i,?_,?_,?_,z.1⟩
      · intro i
        dsimp only
        have := axis_range h i
        have := axis_range j i
        by_cases zip : i=h
        · subst i
          simp [axis,Nat.ne_of_gt le]
        simp [axis,zip]
        split <;> decide
      · simp [axis,Nat.ne_of_gt le]
      · rw [dot_plus,dot_axis u m,dot_axis u lt,← e]
        omega
  obtain ⟨a,sm,n,zero,w⟩ := rows
  refine ⟨a,0,fun i _ => sm i,⟨h,x,n⟩,?_,?_⟩
  · rw [lin,Int.mul_zero,zero,Int.zero_add];simp
  rw [lin,Int.mul_zero,zero,Int.zero_add]
  have := Nat.mul_le_mul_right L w
  omega

theorem thin_excludes (clean : ¬ Thin (List.range k) N L u) (m : h<k) :
    ¬ Source N L u h (u h) ∧ ¬ Source N L u h (-u h) := by
  constructor
  · rintro (⟨j,hj,e⟩|⟨c,lo,hi⟩)
    · exact clean (pair N L m hj (.inl e))
    · exact clean (single m (-c) (by rw [Int.mul_neg]; omega))
  · rintro (⟨j,hj,e⟩|⟨c,lo,hi⟩)
    · exact clean (pair N L m hj (.inr e))
    exact clean (single m c (by omega))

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


theorem paid_odd (s : FreeCut.Run B l) : ∀ x∈l, IsOdd x := by
  induction s with
  | start => simp
  | @step a b x l prev ha hb g pos odd ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact odd
    exact ih _ m

theorem no_output (sched : Schedule B u l) (initial : Stable N L u 0 (z::B) [])
    (oddB : ∀ x∈B,IsOdd x) (paid : ∀ x∈l,IsOdd x) (pos : 0<L)
    (len : l.length≤k) (noclose : ¬Thin (List.range k) N L u) :
    z∉l ∧ Stable N L u l.length (z::B) (l++B) := by
  induction sched with
  | base =>
    refine ⟨List.not_mem_nil,?_⟩
    have sub : bank (z::B) ([]++B) ⊆ bank (z::B) [] := by
      intro t m
      simp only [bank,List.mem_append,List.mem_cons,List.not_mem_nil] at m ⊢
      grind only
    exact fun _ a _ b => initial _ (sub a) _ (sub b)
  | @push a b x l prev ha hb gate ih =>
    simp only [List.length_cons] at len ⊢
    obtain ⟨gone,stable⟩ := ih (fun _ m=>paid _ (List.mem_cons_of_mem _ m)) (by omega)
    have mem : ∀ w, w∈1::B ∨ w∈l → w∈1::(l++B) ∧ IsOdd w := by
      intro w m
      rcases m with h|h
      · rcases List.mem_cons.mp h with rfl|e
        · exact ⟨List.mem_cons_self,one_odd⟩
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ e),oddB _ e⟩
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ h),paid _ (List.mem_cons_of_mem _ h)⟩
    obtain ⟨ma,oa⟩:=mem _ ha
    obtain ⟨mb,ob⟩:=mem _ hb
    have ox:=paid _ List.mem_cons_self
    have no:=thin_excludes noclose len
    constructor
    · intro eq
      have e: z=x := (List.mem_cons.mp eq).resolve_right gone
      subst x
      exact (stable.output ma mb List.mem_cons_self oa ob ox gate).elim no.1 no.2
    rw [List.cons_append]
    rcases shape oa ob ox gate with a'|b'|⟨c,d,v⟩
    · exact stable_one stable (old_mem _ mb) ox pos no.1 a'
    · exact stable_one stable (old_mem _ ma) ox pos no.1 b'
    exact False.elim (no.2 ((stable _ (old_mem _ ma) _ (old_mem _ mb) c d).source v))

theorem forced {P : Int → PolyZ} (model : Table P (z::B) N M)
    (m : 1≤M) (nn : L<N) (pos : 0<L) (cost : M+M<2^(L+1))
    (oddB : ∀ x∈B, IsOdd x) (s : FreeCut.Run B l) (sched : Schedule B u l)
    (out : z∈l) (len : l.length≤k) : Thin (List.range k) N L u := by
  apply Classical.byContradiction
  intro clean
  have w := Stable.base model u m nn cost
  exact (no_output sched w oddB (paid_odd s) pos len clean).1 out

#print axioms forced
end FiniteShift.Pivot

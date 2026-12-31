import QfTight
import FsTwo

/- Use the single exponent of an actual odd-part gate. The determinant has
   no extra output-scale column. Apply the path window bound, not a sum
   of per-bit upper bounds. -/
namespace FiniteShift.Short
open Breakpoint RootThree Tiny
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 1300000

variable {r : List Nat} {N M D L k : Nat} {u v : Vec Nat} {w : Row}
    {q z : Int} {B l : V} {Z : List PolyZ} {goal : PolyZ} {I : Type}

def Wide (k L N : Nat) := L<N ∧ L*Tight.shortCube (k+1)<N

theorem short_slope (A : List (Vec I)) (b c : Vec I) (k N H : Nat)
    (length : A.length≤k) (hk : k≤5)
    (small : ∀ x∈A, ∀ i,(x i).natAbs≤1) (rhs : ∀ i,(b i).natAbs≤H)
    (large : Wide k H N) (sol : Span A (fun i => (N:Int)*c i-b i)) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ Span A (fun i => q*c i) := by
  obtain ⟨B,rs,h,l,non,ann⟩ := select_minor A
  have u:=Nat.le_trans ((minor_unique non).length_le_of_subset h) length
  have sm:∀ x∈B, ∀ i,(x i).natAbs≤1 := fun x hx => small x (h hx)
  have smallB : ∀ t : List I,t.length=B.length → (minor B t).natAbs≤cap k :=
    fun t d=>Nat.le_trans (unit_bound sm d) (cap_small hk u)
  refine ⟨minor B rs,non,smallB _ l,prime43 sm l (Nat.le_trans u hk) non,?_⟩
  have z:∀ i, minor (c::B) (i::rs) = 0 := by
    intro i
    have f:=sol.kills (ann i)
    rw [minor,ext_first] at f
    have up:=Tight.short_augmented (rs:=i::rs) sm rhs (by simp [l])
    have t:=Nat.le_trans up (Nat.mul_le_mul_left H (Tight.short_mono (Nat.succ_le_succ u)))
    have v:=Nat.lt_of_le_of_lt t large.2
    change (ext b (minor B) (i::rs)).natAbs<N at v
    have e : (N:Int)*ext c (minor B) (i::rs) = ext b (minor B) (i::rs) := by omega
    have z' : ext b (minor B) (i::rs)=0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=N) ⟨_,e.symm⟩ (by omega)
    rw [z'] at e
    exact (Int.mul_eq_zero.mp e).resolve_left (by have :=large.1;omega)
  have s := ext_span (m:=fun i t => minor B (i::t)) (minor_span h) c rs
  have e : (fun i => minor B rs*c i) = (fun i => ext c (fun t => minor B (i::t)) rs) := by
    funext i
    have p:=z i
    rw [minor,ext] at p
    rw [Int.mul_comm]
    omega
  rw [e]
  exact s

theorem tight_equation (nd : r.Nodup) (len : r.length≤k) (hk : k≤5)
    (large : Wide k L N) (binary : Light w)
    (light : ∀ i,Tight.window L w Slot.a (index r N 0 u) i < 2^(L+1))
    (zero : val r N u w=0) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ ∃ v, Poly.Equal (liftedRow r N u q v w) [] := by
  let d:=fun (j : Nat) (p : Neighbors r N L u w) => p.val.1.d j-p.val.2.d j
  let c:=fun (p : Neighbors r N L u w) => p.val.1.c-p.val.2.c
  let b:=fun (p : Neighbors r N L u w) =>
    index r N 0 u p.val.1-index r N 0 u p.val.2
  have small : ∀ x∈r.map d,∀ i,(x i).natAbs≤1 := by
    intro x m i
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp m
    have a:=(binary _ i.property.1).2 j
    have e:=(binary _ i.property.2.1).2 j
    unfold d
    omega
  have sol : Span (r.map d) (fun i=>(N:Int)*c i-b i) := by
    have e : (fun i=>(N:Int)*c i-b i)=
        (fun i=>(-1)*dot r (fun j=>d j i) u) := by
      funext i
      unfold d c b
      rw [←idx_sub]
      unfold affine
      grind
    rw [e]
    exact .mul _ (span_dot ..)
  obtain ⟨q,n,h,safe,s⟩:=short_slope _ b c k N L (by simpa using len) hk small
    (fun i=>i.property.2.2) large sol
  obtain ⟨v,eq⟩:=s.extract nd
  let t:=fun j=>(-1)*v j
  refine ⟨q,n,h,safe,t,?_⟩
  have same : ∀ x∈w,∀ y∈w,(index r N 0 u x-index r N 0 u y).natAbs≤L →
      index r q 0 t x=index r q 0 t y := by
    intro x hx y hy a
    have e:=eq ⟨(x,y),hx,hy,a⟩
    dsimp only [d,c] at e
    apply Int.sub_eq_zero.mp
    rw [←idx_sub]
    unfold affine t
    rw [dot_mul,e]
    grind
  intro i
  rw [liftedRow,packet_coeff]
  exact Tight.dyadic_split light same zero i

theorem tight_one (nd : r.Nodup) (len : r.length≤k) (hk : k≤5)
    (large : Wide k L N) (mass : M+D<2^(L+1))
    (hw : Tight.Paths r N L u w k M) (hz : Height goal D)
    (eq : val r N u w=atN goal N) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ ∃ v,
      Poly.Equal (lifted goal N q) (liftedRow r N u q v w) := by
  let t:=neutral goal
  let a:=w++bumpRow t minus none
  have p : ShiftAt r none := by intro n e;cases e
  have ht : Tight.Paths r N L u t k D := Tight.neutral_paths r u k hz large.1
  have bits : Light a := by
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact ⟨(hw.raw.1 _ m).1,(hw.raw.1 _ m).2.1⟩
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp m
    obtain ⟨e,b,_⟩:=ht.raw.1 _ hy
    simp [bump,e,minus,b]
  have light : ∀ i,Tight.window L a Slot.a (index r N 0 u) i < 2^(L+1) := by
    intro i
    rw [show a=w++bumpRow t minus none by rfl,Tight.window_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (hw.localCap _) (ht.charge _ p nd 0 _)) mass
  have zero : val r N u a=0 := by
    change evalPow (w++bumpRow t minus none) _ _=0
    rw [evalPow_append,ht.raw.shift_eval _ p nd]
    change val r N u w+minus.rat 0*val r N u t=0
    rw [eq,show minus.rat 0= -1 by simp [minus,Mult.rat],show t=neutral goal by rfl,neutral_val]
    grind only
  obtain ⟨q,n,b,safe,v,e⟩:=tight_equation nd len hk large bits light zero
  refine ⟨q,n,b,safe,v,?_⟩
  unfold a liftedRow at e
  rw [packet_append,ht.raw.shift_poly _ p nd,show t=neutral goal by rfl,neutral_lift] at e
  exact cancel_rhs [] _ _ 0 0 e


def Plan (r : List Nat) (N L : Nat) (u : Vec Nat) (M : Nat) (B l : V)
    (Z : List PolyZ) (W : List Row) : Prop :=
  W.length=l.length ∧
  (∀ q v, Chain (Printed N q Z) (W.map (liftedRow r N u q v))) ∧
  (∀ q v p, p ∈ W.map (liftedRow r N u q v) → nonzero p) ∧
  ∀ x,x∈1::B ∨ x∈l → ∃ w : Row, Tight.Paths r N L u w l.length (M*2^l.length) ∧
    val r N u w=(x:Rat) ∧
    ∀ q v, liftedRow r N u q v w ∈ Printed N q Z ++ W.map (liftedRow r N u q v)

theorem paid_nz (s : FreeCut.Run B l) : ∀ a∈l,a≠0 := by
  induction s with
  | start => simp
  | @step _ _ x _ _ _ _ _ p _ ih =>
    intro a e
    rcases List.mem_cons.mp e with rfl|m
    · omega
    exact ih _ m

theorem build (s : Schedule B u l) (env : Supplied B Z N M) (pos : L<N) (live : ∀ x∈l,x≠0)
    (nd : r.Nodup) (len : l.length≤r.length) (idx : r=List.range k) :
    ∃ W, Plan r N L u M B l Z W := by
  induction s with
  | base =>
    refine ⟨[],rfl,fun _ _=>.start,by simp,?_⟩
    intro x m
    obtain ⟨p,mem,b,e⟩:=env x (m.resolve_right (List.not_mem_nil))
    refine ⟨neutral p,?_,(neutral_val ..).trans e,?_⟩
    · simpa using Tight.neutral_paths r u 0 b pos
    intro q v
    rw [neutral_lift]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)
  | @push a b x l prev ha hb gate ih =>
    obtain ⟨W,lw,C,H,R⟩:=ih (fun _ e=>live _ (List.mem_cons_of_mem _ e)) (by simp only [List.length_cons] at len;omega)
    obtain ⟨w,hw,ew,mw⟩:=R _ ha
    obtain ⟨p,hp,ep,mp⟩:=R _ hb
    obtain ⟨m,n,g⟩:=gate
    have j : l.length∈r := by
      rw [idx,List.mem_range]
      rw [idx,List.length_range,List.length_cons] at len
      exact len
    have t : ShiftAt r (some l.length) := by intro i e;cases e;exact j
    let f:=bumpRow w m (some l.length) ++ bumpRow p n (some l.length)
    have e (q : Int) (v : Vec Nat) : liftedRow r N u q v f=
        scaleP (m.asMon (u l.length) (v l.length)) (liftedRow r N u q v w) ++
        scaleP (n.asMon (u l.length) (v l.length)) (liftedRow r N u q v p) := by
      unfold liftedRow f
      rw [packet_append,hw.raw.shift_poly _ t nd,hp.raw.shift_poly _ t nd]
      rfl
    have fval : val r N u f=(x:Rat) := by
      unfold val f
      rw [evalPow_append,hw.raw.shift_eval _ t nd,hp.raw.shift_eval _ t nd,ew,ep]
      exact g
    refine ⟨f::W,by simp [lw],?_,?_,?_⟩
    · intro q v
      rw [List.map_cons,e]
      exact .push (C _ _) (mw _ _) (mp _ _) (m.signed _) (n.signed _)
    · intro q v y hy
      rw [List.map_cons] at hy
      rcases List.mem_cons.mp hy with rfl|a
      · apply packet_live
        change val r N u f≠0
        simp only [fval,ne_eq,Rat.intCast_eq_zero_iff]
        exact live _ List.mem_cons_self
      exact H _ _ _ a
    intro y hy
    by_cases h:y=x
    · subst y
      refine ⟨f,?_,?_,fun _ _=>List.mem_append_right _ List.mem_cons_self⟩
      · rw [List.length_cons,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
        refine ⟨(hw.raw.shift_aux m j nd).append (hp.raw.shift_aux n j nd),?_⟩
        intro z
        unfold f
        rw [Tight.window_append]
        exact Nat.add_le_add (hw.charge _ t nd 0 _) (hp.charge _ t nd 0 _)
      exact fval
    have h' : y∈1::B ∨ y∈l := hy.imp_right (fun a=>(List.mem_cons.mp a).resolve_left h)
    obtain ⟨b,r,e,s⟩:=R _ h'
    refine ⟨b,r.mono (by simp) ?_,e,?_⟩
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by simp))
    intro q v
    exact List.mem_append.mpr ((List.mem_append.mp (s _ _)).imp_right (List.mem_cons_of_mem _))

theorem live_cut (s : FreeCut.Run B l) (out : z∈l) (env : Supplied B Z N M)
    (hz : Height goal D) (eq : atN goal N=(z:Rat))
    (len : l.length≤k) (hk : k≤5) (large : Wide k L N)
    (mass : M*2^k+D<2^(L+1)) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ ∃ W, Chain (Printed N q Z) W ∧
      W.length≤k ∧ (∀ p∈W,nonzero p) ∧ ∃ w∈Printed N q Z++W, Poly.Equal (lifted goal N q) w := by
  obtain ⟨u,p⟩:=schedule s
  obtain ⟨W,lw,c,zp,a⟩:=build p env large.1 (paid_nz s) (r:=List.range k) List.nodup_range
    (by simpa using len) rfl
  obtain ⟨w,b,e,m⟩:=a z (.inr out)
  have B:=b.mono len (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) len))
  obtain ⟨q,n,h,safe,v,y⟩:=tight_one List.nodup_range (Nat.le_of_eq List.length_range) hk
    large mass B hz (e.trans eq.symm)
  exact ⟨q,n,h,safe,_,c _ v,by simpa [lw] using len,zp _ _,_,m _ _,y⟩

#print axioms live_cut
end FiniteShift.Short

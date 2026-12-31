import ByPathSlot
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

/-- Sum of H descending exponents w, w-2L, ... . -/
def need (w H L:Nat) : Int :=
  (H:Int)*w-(L:Int)*((H:Int)*((H:Int)-1))

theorem need_next (w H L:Nat) :
    need w (H+1) L=need w H L+w-2*((L:Int)*H):=by
  simp only [need,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_add,
    Int.mul_sub,Int.mul_one,Int.add_sub_cancel]
  omega

theorem need_one (w H L:Nat) (lo:2≤H) (wide:3≤L) :
    need w H L+2*H≤need w H 1:=by
  have a:=Int.mul_le_mul_of_nonneg_left
    (show (1:Int)≤(H:Int)-1 by omega) (show 0≤(H:Int) by omega)
  rw [Int.mul_one] at a
  have b:=Int.mul_le_mul_of_nonneg_right
    (show (3:Int)≤(L:Int) by omega) (show 0≤(H:Int)*((H:Int)-1) by omega)
  simp only [need,Int.natCast_one,Int.one_mul]
  omega

variable {R T:Nat}

theorem pack (v:Valid a k) (hw:w+2=a+2*k) (ok:Solves l (targets a k))
    (cl:Clean a n w (M (2*d)) l) (hd:1≤d) (low:2*d<a)
    (lv:Levels l s D) (hL:L+1=2*D)
    (pick:∀r,r<R→slot d L r<k ∧ slot d L r≤T*r) :
    ∃t:Net,t⊆l ∧ t.Nodup ∧ need w R T≤total (More n (2*d)) t ∧
      ∀c∈t,∃r,r<R ∧ Zone (2*d) D (site w d L r) c:=by
  induction R with
  | zero=>
    exact ⟨[],List.nil_subset _,.nil,by simp [total,need],by simp⟩
  | succ R ih=>
    obtain ⟨t,st,nd,fee,route⟩:=ih (fun r h=>pick r (by omega))
    obtain ⟨last,lb⟩:=pick R (by omega)
    obtain ⟨hi,mi⟩:=site_target v hw last
    obtain ⟨a',sa,fresh,pay,zone⟩:=route_set cl (by omega) (by omega) low lv hi (covered v ok mi)
    refine ⟨t++a',?_,?_,?_,?_⟩
    · intro c m
      exact (List.mem_append.mp m).elim (fun u=>st u) (fun u=>sa u)
    · refine List.nodup_append.mpr ⟨nd,fresh,?_⟩
      intro c m v mv e
      subst v
      obtain ⟨r,h,p⟩:=route c m
      have r0:=(pick r (by omega)).1
      exact zone_disjoint hd hL h (by omega) (by omega) p (zone c mv)
    · rw [sum_cat,need_next]
      have e:((T*R:Nat):Int)=(T:Int)*R:=by simp
      unfold site at pay
      omega
    intro c m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨r,h,p⟩:=route c m
      exact ⟨r,by omega,p⟩
    exact ⟨R,by omega,zone c m⟩

theorem packing (v:Valid a k) (hw:w+2=a+2*k) (ok:Solves l (targets a k))
    (cl:Clean a n w (M (2*d)) l) (hd:1≤d) (low:2*d<a)
    (lv:Levels l s D) (hL:L+1=2*D)
    (pick:∀r,r<R→slot d L r<k ∧ slot d L r≤T*r) :
    need w R T≤total (delta n) l+if M (2*(2*d))∈labels l then 2*d else 0:=by
  obtain ⟨t,st,nd,fee,_⟩:=pack v hw ok cl hd low lv hL pick
  rw [←more_sum n (List.nodup_cons.mp cl.nd).2]
  exact Int.le_trans fee (sum_subset (f:=More n (2*d))
    (fun c m=>Int.le_trans (on_path cl low c m) (basic n _ c)) st nd)

structure Size (k D H L:Nat) : Prop where
  depth:2≤D
  length:L+1=2*D
  count:1≤H
  last: L*(H-1)<k
  full: k≤L*H

theorem Size.step (h:Size k D H L) : 3≤L:=by
  have:=h.depth;have:=h.length;omega

theorem Size.short (h:Size k D H L) (hh:2≤H) : 2*H≤k:=by
  have:=Nat.mul_le_mul_right (H-1) h.step
  have:=h.last;omega

theorem Size.inside (h:Size k D H L) (hr:r<H) : L*r<k:=by
  have:=Nat.mul_le_mul_left L (show r≤H-1 by omega)
  have:=h.last;omega

/-- The general one-helper lower bound for an even-index Mersenne.
    Select H pairwise disjoint backward paths. If the helper is large
    enough to synthesize a target using two copies of itself, a short
    extra path or the unused spacing covers that possible discount. -/
theorem even_bound (v:Valid a k) (hw:w+2=a+2*k) (ok:Solves l (targets a k))
    (cl:Clean a n w (M b) l) (hb:2≤b) (eb:b%2=0) (low:b<a)
    (lv:Levels l s D) (h:Size k D H L) (hh:2≤H) :
    need w H L≤total (delta n) l:=by
  obtain ⟨d,rfl⟩:∃d,b=2*d:=⟨b/2,by omega⟩
  have hd:1≤d:=by omega
  have even:=v.even;have length:=v.span
  have small:=h.short hh
  by_cases special:M (2*(2*d))∈labels l
  · have other:M (2*(2*d))≠M (2*d):=fun e=>by have:=M_inj e;omega
    obtain ⟨j,band,e⟩:=cl.pool special other
    have:=M_inj e;have:=band.1
    have less:H≤d:=by omega
    have shift:=need_one w H L hh h.step
    by_cases same:H=d
    · have u:=packing v hw ok cl hd low lv h.length (R:=H) (T:=1) (by
        intro r hr;rw [slot_small (by omega)];omega)
      rw [ite_eq_left special] at u
      omega
    have u:=packing v hw ok cl hd low lv h.length (R:=H+1) (T:=1) (by
      intro r hr;rw [slot_small (by omega)];omega)
    rw [ite_eq_left special,need_next] at u
    simp only [Int.natCast_one,Int.one_mul] at u
    omega
  have u:=packing v hw ok cl hd low lv h.length (R:=H) (T:=L) (by
    intro r hr
    have x:=slot_le d r (show 1≤L by have:=h.step;omega)
    have:=h.inside hr
    exact ⟨by omega,x⟩)
  rw [ite_eq_right special] at u
  omega

#print axioms even_bound
end WordBits.Frontier

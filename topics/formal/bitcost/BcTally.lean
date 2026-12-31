import BcBucket
namespace WordBits
set_option maxHeartbeats 1800000
variable {a k n w i:Nat} {l:Net} {c:Cell}

noncomputable def allot (a n:Nat) : Nat→Cell→Int
  | 0=>fun _=>0
  | k+1=>fun c=>charge n (a+2*k) c+allot a n k c

theorem succ_allot (a n k:Nat) (c:Cell) :
    allot a n (k+1) c=charge n (a+2*k) c+allot a n k c:=rfl

theorem off (pick:Pick i c.z) (large:a+2*k≤i) (n:Nat) : allot a n k c=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have ne:¬Pick (a+2*k) c.z:=fun p=>by have:=exclusive p pick;omega
    rw [succ_allot,miss ne,ih (by omega),Int.zero_add]

theorem grant (a k:Nat) (p:0≤units n c) : allot a n k c≤units n c := by
  induction k with
  | zero=>exact p
  | succ k ih=>
    rw [succ_allot]
    by_cases h:Pick (a+2*k) c.z
    · rw [hit h,off h (Nat.le_refl _),Int.add_zero];exact Int.le_refl _
    rw [miss h,Int.zero_add];exact ih

theorem budget (hn:2≤n) (h:w≤n) (cl:Legal l) (b:Fits l w) (a k:Nat) :
    total (allot a n k) l≤total (units n) l:=by
  induction cl with
  | base=>exact Int.le_refl _
  | step cl _ my oc ih=>
    rw [total_cons,total_cons]
    exact Int.add_le_add (grant a k (nonneg hn h cl b my oc)) (ih b.tail)

theorem distribute (l:Net) (a n k:Nat) :
    total (allot a n (k+1)) l=total (charge n (a+2*k)) l+total (allot a n k) l := by
  induction l with
  | nil=>rfl
  | cons c t ih=>
    rw [total_cons,total_cons,total_cons,ih,succ_allot]
    omega

theorem fund (hn:2≤n) (h:w≤n) (ha:4≤a) (cl:Legal l) (b:Fits l w)
    (cover:targets a k⊆labels l) :
    (k:Int)*(n+1)≤total (allot a n k) l := by
  induction k with
  | zero=>
    have h0:total (allot a n 0) l=0:=by
      clear cover b cl
      induction l with
      | nil=>rfl
      | cons c t ih=>rw [total_cons,ih,allot];rfl
    rw [h0];simp
  | succ k ih=>
    have lo:=class_floor hn h (show 2≤a+2*k by omega) cl b (cover List.mem_cons_self)
    have prev:=ih (fun _ m=>cover (List.mem_cons_of_mem _ m))
    rw [distribute,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

/-- A lower bound against *arbitrary* word counts, even when extra helpers
    are introduced to reduce the bit objective. -/
theorem regardless (hn:2≤n) (h:w≤n) (v:Valid a k) (s:Solves l (targets a k)) (b:Fits l w) :
    (k:Int)*(n+1)≤total (units n) l :=
  Int.le_trans (fund hn h v.large s.1 b (covered v s)) (budget hn h s.1 b a k)

theorem strict_two (hn:2≤n) (h:w≤n) (v:Valid a k) (hw:a+2*k≤w+2)
    (hk:1≤k) (s:Solves l (targets a k)) (b:Fits l w) :
    baseline a k n<2*total (units n) l := by
  have lo:=regardless hn h v s b
  have u:=Int.mul_lt_mul_of_pos_left
    (show (n:Int)+a+k<2*(n+1:Int) by omega) (show (0:Int)<k by omega)
  unfold baseline
  rw [Int.mul_left_comm (k:Int) 2] at u
  omega

#print axioms regardless
#print axioms strict_two
end WordBits

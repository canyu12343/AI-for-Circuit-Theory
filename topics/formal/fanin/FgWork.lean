import FgPrefix
namespace FanIn.Sample
noncomputable section
variable {g d W a b n c q : Nat}

def widthAt (ss : List (Stage g d W a b)) (j : Nat) : Int :=
   (((ss.map fun s => W*s.D)[j]?.getD 0:Nat):Int)

/-- Each shift tuple pays for the empty prefix, then all children of each
retained prefix. The charge includes children which fail their next test. -/
def visits (ss : List (Stage g d W a b)) (us : List Nat) (z : Nat) : Int :=
  (us.length:Int) + tot (List.range ss.length) fun j => widthAt ss j * retained ss us j z

def work (q n c : Nat) (ss : List (Stage g d W a b)) : Int :=
  (q:Int) * (n:Int)^c + tot (List.range ss.length)
    fun j => widthAt ss j * ((n:Int)^c * ((optionsBefore ss j:Int)*(↑(q/((g^d)^j)):Int)))

theorem visits_nonneg (ss : List (Stage g d W a b)) (us : List Nat) (z : Nat) :
    0 ≤ visits ss us z :=
  Int.add_nonneg (Int.natCast_nonneg _) (tot_nonneg (fun _ _ =>
    Int.mul_nonneg (Int.natCast_nonneg _) (retained_nonneg _ _ _ _)))

theorem work_exact (ss : List (Stage g d W a b)) (hg : 0 < g)
    (hd : (g^d)^ss.length ∣ q) {zs : List (List Nat)} (hz : zs ∈ draws q n c) :
    tot (List.range q) (visits ss (sums zs)) = work q n c ss := by
  have hz' := valid_draw hz
  have hlen : ((sums zs).length:Int) = (n:Int)^c := by
    rw [sum_count zs (n := n) (fun l hl => (hz'.2 l hl).1),hz'.1,Int.natCast_pow]
  unfold visits work
  rw [tot_add,tot_const, List.length_range,hlen,swap]
  congr 1
  apply tot_congr
  intro j hj
  rw [tot_lmul,retained_all _ _ hg hd (Nat.le_of_lt (List.mem_range.mp hj)),hlen]

def over (ss : List (Stage g d W a b)) (cap : Int) (zs : List (List Nat)) (z : Nat) : Prop :=
  cap < visits ss (sums zs) z

theorem over_bound (ss : List (Stage g d W a b)) (hg : 0 < g)
    (hd : (g^d)^ss.length ∣ q) {zs : List (List Nat)} (hz : zs ∈ draws q n c)
    {cap j : Int} (ht : 0 ≤ cap) (hw : work q n c ss < (cap+1)*(j+1)) :
    number (List.range q) (over ss cap zs) ≤ j := by
  have hu := work_exact ss hg hd hz
  have hm := markov (p:=over ss cap zs) (xs:=List.range q) (f:=visits ss (sums zs))
     (t:=cap+1) (fun _ _ => visits_nonneg _ _ _) (fun _ _ h => by unfold over at h;omega)
  rw [hu] at hm
  have hh := Int.lt_of_le_of_lt hm hw
  have hl := Int.lt_of_mul_lt_mul_left hh (by omega : 0 ≤ cap+1)
  omega
end
end FanIn.Sample

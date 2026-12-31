import FrOrders
import FrTags

/-! The same integer payload in block order and as a sum of tagged powers. -/
namespace FanIn.Separation

variable {g p q k h : Nat}

def packet (g w : Nat) : Code → Nat
  | [] => 0
  | (i,b) :: xs => (g-1)^i * g^b + g^w * packet g w xs

def render (g h p w : Nat) (xs : Code) : Nat := g^h*(g-1)^p + packet g w xs

private theorem tail_factor {u : Nat} (xs : Code)
    (lo : ∀ z ∈ xs, u ≤ z.2) : g^u ∣ packet g k xs := by
  induction xs with
  | nil => simp [packet]
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    exact Nat.dvd_add
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (lo (i,b) (by simp))) _)
      (Nat.dvd_mul_left_of_dvd (ih (fun z hz => lo z (by simp [hz]))) _)

private theorem factor {x : Entry} {xs : Code}
    (lo : ∀ z ∈ xs, x.2 ≤ z.2) :
    ∃ t, packet g k xs = g^x.2*t ∧
      packet g k (x::xs) = g^x.2*((g-1)^x.1 + g^k*t) := by
  obtain ⟨t,ht⟩ := tail_factor (g:=g) (k:=k) xs lo
  refine ⟨t,ht,?_⟩
  rw [packet,ht,Nat.mul_add (g^x.2)]
  ac_rfl

private theorem packet_eq (hg : 3 ≤ g) (space : g^(2*g)*p ≤ g^k) (hk : 0 < k)
    {xs ys : Code} (lx : ∀ z ∈ xs, z.1 < p)
    (ly : ∀ z ∈ ys, z.1 < p) (len : xs.length=ys.length)
    (sx : xs.Pairwise (fun a b => a.2 ≤ b.2))
    (sy : ys.Pairwise (fun a b => a.2 ≤ b.2))
    (eq : packet g k xs = packet g k ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp sx
      obtain ⟨c,d⟩ := List.pairwise_cons.mp sy
      obtain ⟨t,tx,px⟩ := factor (x:=x) (g:=g) (k:=k) a
      obtain ⟨r,ty,py⟩ := factor (x:=y) (g:=g) (k:=k) c
      rw [px,py] at eq
      obtain ⟨e₁,e₂,e₃⟩ := recover hg space hk (lx _ (by simp : x ∈ x::xs))
        (ly _ (by simp : y ∈ y::ys)) eq
      have tail := ih (ys := ys) (fun z hz => lx z (by simp [hz]))
        (fun z hz => ly z (by simp [hz])) (by simpa using len) b d
        (by rw [tx,ty,e₂,e₃])
      rw [Prod.ext e₁ e₂, tail]

theorem fields {xs : Code} (hm : xs ∈ orders q p) :
    ((arrange xs).map Prod.fst).Perm (List.range p) ∧ (arrange xs).length = p ∧
    ∀ z ∈ arrange xs, z.1 < p ∧ z.2 < q := by
  obtain ⟨perm,small⟩ := orders_spec hm
  have labels := ((arranged xs).1.map Prod.fst).trans perm
  exact ⟨labels,by simpa using labels.length_eq,
    fun z hz => small z ((arranged xs).1.mem_iff.mp hz)⟩

theorem render_eq (hg : 3 ≤ g) (space : g^(2*g)*p ≤ g^k) (hk : 0 < k) (h : Nat) :
    ∀ xs ∈ orders q p, ∀ ys ∈ orders q p,
      render g h p k (arrange xs) = render g h p k (arrange ys) → xs=ys := by
  intro xs hx ys hy eq
  obtain ⟨_,lx,bx⟩ := fields hx
  obtain ⟨_,ly,by'⟩ := fields hy
  have same := packet_eq hg space hk (fun i hi => (bx i hi).1)
    (fun j hj => (by' j hj).1) (lx.trans ly.symm) (arranged xs).2
    (arranged ys).2 (Nat.add_left_cancel eq)
  exact orders_eq hx hy ((arranged xs).1.symm.trans (same.symm ▸ (arranged ys).1))

def place (w : Nat) : Nat → Code → Code
  | _, [] => []
  | s, (i,b)::xs => (i,s+b)::place w (s+w) xs

def mass (g : Nat) (xs : Code) :=
  (xs.map fun z => (g-1)^z.1 * g^z.2).sum

theorem mass_middle (g i e : Nat) (l r : Code) :
    mass g (l ++ (i,e)::r) = (g-1)^i * g^e + mass g (l++r) := by
  simp only [mass, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  ac_rfl

theorem placement (g w s : Nat) (xs : Code) (small : ∀ z ∈ xs, z.2 < q) :
    (place w s xs).map Prod.fst = xs.map Prod.fst ∧
    (∀ z ∈ place w s xs, z.2 < s+q+w*(xs.length-1)) ∧
    mass g (place w s xs) = g^s * packet g w xs := by
  induction xs generalizing s with
  | nil => simp [place, mass, packet]
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    obtain ⟨labels,below,term⟩ := ih (s+w) (fun z hz => small z (by simp [hz]))
    rw [place, List.map_cons, List.map_cons, labels]
    refine ⟨rfl,?_,?_⟩
    · intro z hz
      rw [List.length_cons,Nat.add_sub_cancel]
      rcases List.mem_cons.mp hz with e|e
      · subst z
        have hb : b<q := small (i,b) (by simp)
        dsimp
        omega
      · have hpos : xs ≠ [] := by
          intro empty
          simp [empty,place] at e
        have pos : 1 ≤ xs.length := by
          cases xs <;> simp_all
        have le := below z e
        rw [Nat.mul_sub,Nat.mul_one] at le
        have := Nat.mul_le_mul_left w pos
        rw [Nat.mul_one] at this
        omega
    · change (g-1)^i*g^(s+b) + mass g (place w (s+w) xs) =
        g^s*((g-1)^i*g^b + g^w*packet g w xs)
      rw [term,Nat.pow_add,Nat.pow_add,Nat.mul_add (g^s)]
      ac_rfl

end FanIn.Separation

import SuDepthTable
import SuDepthPacking

/-!
Packets are partial sums represented by a single timed wire. Their
lower-copy positions are disjoint, and their arrival capacities are
powers of two. The position survives a self-copy and one of the two
positions survives a join.
-/
namespace Shift.Positive

structure Packet where
  pos : Nat
  raw : Nat
  level : Nat
deriving Repr, DecidableEq

def Packet.room (p : Packet) := 2^p.level

def cash (f : Packet → Nat) (l : List Packet) := (l.map f).sum

@[simp] theorem cash_nil (f : Packet → Nat) : cash f [] = 0 := rfl

@[simp] theorem cash_cons (f : Packet → Nat) (p : Packet) (l : List Packet) :
    cash f (p::l) = f p + cash f l := by simp [cash]

@[simp] theorem cash_append (f : Packet → Nat) (l r : List Packet) :
    cash f (l++r) = cash f l + cash f r := by simp [cash]

theorem cash_perm {l r : List Packet} (f : Packet → Nat) (p : l.Perm r) :
    cash f l = cash f r := by
  induction p with
  | nil => rfl
  | cons e _ ih => simp only [cash_cons, ih]
  | swap x y l => simp only [cash_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem cash_le {l : List Packet} {p : Packet} (f : Packet → Nat)
    (hp : p ∈ l) : f p ≤ cash f l := by
  obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp hp
  rw [eq,cash_append,cash_cons]
  omega

def Serves (b : Nat) (a : Plan) (p : Packet) :=
  ∃ e u : Nat, b*p.pos ≤ e ∧ e < b*(p.pos+1) ∧ Ready a u p.level ∧ p.raw=2^e*u

theorem Serves.mono {b : Nat} {a c : Plan} {p : Packet} (h : Serves b a p)
    (sub : a ⊆ c) : Serves b c p := by
  obtain ⟨e,u,lo,hi,hu,eq⟩ := h
  exact ⟨e,u,lo,hi,hu.mono sub,eq⟩

def Bin (b : Nat) (a : Plan) (l : List Packet) := ∀ p ∈ l, Serves b a p

theorem Bin.mono {b : Nat} {a c : Plan} {l : List Packet} (h : Bin b a l)
    (sub : a ⊆ c) : Bin b c l := fun p hp => (h p hp).mono sub

theorem Serves.exit {b : Nat} {a : Plan} {p : Packet} (h : Serves b a p)
    (odd : p.raw%2=1) : Ready a p.raw p.level := by
  obtain ⟨e,u,_,_,hu,eq⟩ := h
  rw [odd_shift_zero odd eq,Nat.pow_zero,Nat.one_mul] at eq
  rw [eq]
  exact hu

def Entry.pkt (b : Nat) (e : Entry) : Packet := ⟨e.pos,Entry.low b e,rank (wt e.digit)⟩

theorem packets {b cap : Nat} {a : Plan} {l : List Entry}
    (tab : ReadyTable cap b a) (dig : Digits b l) (lim : total (Entry.low b) l ≤ cap) :
    Bin b a (l.map (Entry.pkt b)) ∧
    cash Packet.room (l.map (Entry.pkt b)) ≤ 2*total (fun e => wt e.digit) l ∧
    cash Packet.raw (l.map (Entry.pkt b)) = total (Entry.low b) l ∧
    (l.map (Entry.pkt b)).map Packet.pos = l.map Entry.pos := by
  induction l with
  | nil => simp [Bin]
  | cons e l ih =>
    rw [total_cons] at lim
    obtain ⟨bin,paid,eq,ids⟩ := ih (fun u hu => dig _ (List.mem_cons_of_mem _ hu)) (by omega)
    obtain ⟨hp,hb⟩ := dig _ (List.mem_cons_self ..)
    have bill := rank_price (wt_pos hp)
    simp only [List.map_cons,cash_cons,total_cons]
    refine ⟨?_,?_,?_,?_⟩
    · intro p hin
      rcases List.mem_cons.mp hin with rfl|he
      · obtain ⟨t,u,odd,shift⟩ := odd_part _ hp
        have up : 0 < u := by omega
        have bound : u ≤ e.digit := by
          rw [shift]
          exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        have lim' : e.digit ≤ cap := Nat.le_trans
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (show Entry.low b e ≤ cap by omega)
        have pe : t < b := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [shift] at hb
          exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ up) hb
        refine ⟨b*e.pos+t,u,by dsimp [Entry.pkt]; omega,?_,?_,?_⟩
        · dsimp only [Entry.pkt]
          rw [Nat.mul_succ]; omega
        · dsimp only [Entry.pkt]
          rw [shift,wt_scale]
          exact tab u odd (by omega) (by omega)
        · dsimp only [Entry.pkt,Entry.low]
          rw [shift,Nat.pow_add,Nat.mul_assoc]
      · exact bin _ he
    · dsimp only [Entry.pkt,Packet.room]
      omega
    · dsimp only [Entry.pkt]
      rw [eq]
    · dsimp only [Entry.pkt]
      rw [ids]

theorem joinPackets {b cap : Nat} {a : Plan} {p q : Packet}
    (ok : Timed cap a) (u : Serves b a p) (v : Serves b a q)
    (sep : p.pos≠q.pos) (lim : p.raw+q.raw≤cap) :
    ∃ (z : Packet) (row : Gate × Nat), Timed cap (row::a) ∧ Serves b (row::a) z ∧
      z.raw=p.raw+q.raw ∧ z.level=max p.level q.level+1 ∧ (z.pos=p.pos ∨ z.pos=q.pos) := by
  obtain ⟨i,x,il,ih,hx,ex⟩ := u
  obtain ⟨j,y,jl,jh,hy,ey⟩ := v
  have ne : i≠j := by
    by_cases lt : p.pos < q.pos
    · have : b*(p.pos+1) ≤ b*q.pos := Nat.mul_le_mul_left b lt; omega
    · have rev : q.pos+1 ≤ p.pos := by omega
      have := Nat.mul_le_mul_left b rev
      omega
  let d := max p.level q.level
  obtain ⟨g,hg,ready,eq⟩ := combine (d:=d) ok (hx.later (Nat.le_max_left _ _))
    (hy.later (Nat.le_max_right _ _)) ex ey ne lim
  by_cases lt : i<j
  · rw [Nat.min_eq_left (Nat.le_of_lt lt)] at eq
    exact ⟨⟨p.pos,p.raw+q.raw,d+1⟩,(g,d+1),hg,⟨i,g.val,il,ih,ready,eq⟩,rfl,rfl,Or.inl rfl⟩
  · rw [Nat.min_eq_right (by omega)] at eq
    exact ⟨⟨q.pos,p.raw+q.raw,d+1⟩,(g,d+1),hg,⟨j,g.val,jl,jh,ready,eq⟩,rfl,rfl,Or.inr rfl⟩

def Packet.duplicate (d : Nat) (p : Packet) : Packet :=
  ⟨p.pos,p.raw+2^d*p.raw,p.level+1⟩

theorem Serves.duplicate {b cap d : Nat} {a : Plan} {p : Packet}
    (h : Serves b a p) (ok : Timed cap a) (hd : 0<d) (lim : p.raw+2^d*p.raw≤cap) :
    ∃ row : Gate × Nat, Timed cap (row::a) ∧ Serves b (row::a) (p.duplicate d) := by
  obtain ⟨i,x,il,ih,hx,ex⟩ := h
  have ey : 2^d*p.raw=2^(d+i)*x := by rw [Nat.pow_add,Nat.mul_assoc,ex]
  obtain ⟨g,hg,ready,eq⟩ := combine ok hx hx ex ey (by omega) lim
  rw [Nat.min_eq_left (by omega)] at eq
  exact ⟨(g,p.level+1),hg,⟨i,g.val,il,ih,ready,eq⟩⟩

end Shift.Positive

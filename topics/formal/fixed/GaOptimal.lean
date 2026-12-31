import GaPlan

namespace Fixed.Tri

def rev (m i : Nat) := m-1-i

def pick (m i : Nat) := d m (2*(rev m i))

def optimal (m : Nat) : Nat → Nat
  | 0 => start m
  | i+1 => 2*optimal m i - pick m i

theorem op_zero (m : Nat) : optimal m 0=start m := rfl
theorem op_step (m i : Nat) : optimal m (i+1)=2*optimal m i-pick m i := rfl

end Fixed.Tri

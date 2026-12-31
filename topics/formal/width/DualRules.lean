import Circuit

/- Arithmetic interface, independent of the graph transformation. -/
namespace Safe.Dual
open Gap

def Small (M a : Int) := 0<a ∧ a<M ∧ IsOdd a
def Allowed (M J a : Int) := Small M a ∨ a=J
def Same (a b c d : Int) := (a=c ∧ b=d) ∨ (a=d ∧ b=c)
def Three (M J H : Int) :=
  ∃ a b c d e f : Int,
    Allowed M J a ∧ Allowed M J b ∧ Allowed M J c ∧ Allowed M J d ∧
    Allowed M J e ∧ Allowed M J f ∧
    Gate a b H ∧ Gate c d H ∧ Gate e f H ∧
    ¬Same a b c d ∧ ¬Same a b e f ∧ ¬Same c d e f

def Classification (w : Nat) : Prop :=
  ∀ J H : Int, let M := (2:Int)^w
  M≤J → J<H → M^3≤H → IsOdd J → IsOdd H → Three M J H →
  ∃ a b : Int, Small M a ∧ Small M b ∧
    (∀ c d, Small M c → Small M d → (Gate c d H ∨ Gate c d J) → Same a b c d) ∧
    (∀ c, Small M c → Gate H J c → c=a ∨ c=b ∨ Gate a a c ∨ Gate b b c)

end Safe.Dual

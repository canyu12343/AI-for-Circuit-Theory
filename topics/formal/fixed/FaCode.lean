import FaBookDigits

namespace Fixed.Four.Power

inductive Label where
  | a | b | c | ab | ac | bc | d
  deriving DecidableEq, Repr

namespace Label

def basic (i : Fin 3) : Word := ⟨⟨true,0⟩,book.words i⟩
def twice (i : Fin 3) : Word := ⟨⟨true,1⟩,book.words i⟩
def last : Word := ⟨⟨true,0⟩,D⟩

def words : Label → List Word
  | .a => [basic 0]
  | .b => [basic 1]
  | .c => [basic 2]
  | .ab => [basic 0,basic 1]
  | .ac => [basic 0,basic 2]
  | .bc => [twice 1,basic 2]
  | .d => [last]

def total : Label → Int
  | .a => weight (book.words 0)
  | .b => weight (book.words 1)
  | .c => weight (book.words 2)
  | .ab => weight (book.words 0)+weight (book.words 1)
  | .ac => weight (book.words 0)+weight (book.words 2)
  | .bc => 2*weight (book.words 1)+weight (book.words 2)
  | .d => weight D

def exps : Label → List Int
  | .a => book.words 0
  | .b => book.words 1
  | .c => book.words 2
  | .ab => book.words 0 ++ book.words 1
  | .ac => book.words 0 ++ book.words 2
  | .bc => (book.words 1).map (fun i => i+1) ++ book.words 2
  | .d => D

def need : Label → Nat
  | .a | .b | .c => 3
  | .ab | .ac | .bc => 6
  | .d => 8

def bits (s : Label) := lower s.exps
def shift (s : Label) := low s.exps
def value (s : Label) := binary s.bits

theorem spaced (s : Label) : Spaced s.exps := by
  cases s with
  | a => exact letter_spaced 0
  | b => exact letter_spaced 1
  | c => exact letter_spaced 2
  | ab => exact joint_spaced (a:=0) (b:=1) (by decide)
  | ac => exact joint_spaced (a:=0) (b:=2) (by decide)
  | bc => exact twice_spaced (a:=1) (b:=2) (by decide)
  | d => exact D_spaced

theorem exps_weight (s : Label) : weight s.exps=s.total := by
  cases s <;> simp only [exps,total,weight_append,weight_bump (book.nonneg 1)]

theorem length (s : Label) : s.bits.length=s.need := by
  unfold bits
  rw [lower_length]
  cases s <;> simp only [exps,need,List.length_append,List.length_map,book.len,bridgeD.len]

theorem scaled (s : Label) : s.total=2^s.shift*s.value :=
  s.exps_weight.symm.trans s.spaced.scaled

theorem odd (s : Label) : ¬ (2:Int) ∣ s.value := s.spaced.odd
theorem pos (s : Label) : 0<s.value := s.spaced.pos
theorem ordered (s : Label) : s.bits.Pairwise (fun i j => i+2048 ≤ j) := s.spaced.ordered

#print axioms scaled
#print axioms odd
#print axioms ordered
end Label
end Fixed.Four.Power

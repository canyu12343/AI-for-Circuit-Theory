import BcMeasure

/- The equality used below is the natural carry-saving convention.
   An independent bound permits either carry decision at every gate.
   Only r=0 gates can occur in the comparisons in this study. -/
namespace WordBits
set_option maxHeartbeats 1500000
variable {a i k n:Nat}

def gain (n:Nat) (c:Cell) : Nat :=
  match c.op with
  | .minusR=>0
  | .minusL=>c.p
  | .plus=>if c.p≤msb n c.y then c.p else msb n c.z

def baseCost (n:Nat) (c:Cell) : Int := (msb n c.z:Int)+1-(gain n c:Int)
def carry (n:Nat) (c:Cell) : Int :=
  if msb n c.x+c.p<msb n c.z+c.r ∧ msb n c.y<msb n c.z+c.r then 1 else 0
def units (n:Nat) (c:Cell) : Int:=baseCost n c-carry n c
def total (f:Cell→Int) (l:Net) := (l.map f).sum

def flexible (n:Nat) (f:Cell→Int) :=
  ∀ c:Cell, c.r=0 → baseCost n c-1≤f c ∧ f c≤baseCost n c

theorem unit_ok (n:Nat) : flexible n (units n) := by
  intro c _
  unfold units carry
  split <;> omega

theorem direct_price (h:2≤n) (t:2≤i) :
    baseCost n (direct i)=(n:Int)+i+1 ∧ carry n (direct i)=0 ∧ gain n (direct i)=0 := by
  simp [baseCost,carry,gain,direct,prod h t,one h]

theorem seed_price (h:2≤n) :
    baseCost n helper=(n:Int)+2 ∧ carry n helper=1 ∧ gain n helper=1 := by
  simp only [baseCost,carry,gain,helper,three h,one h]
  grind

theorem ext_price (h:2≤n) (t:2≤i) :
    baseCost n (extend i)=(n:Int)+3 ∧ carry n (extend i)=0 ∧ gain n (extend i)=i := by
  simp only [baseCost,carry,gain,extend,prod h t,prod h (by omega:2≤i+2),three h]
  grind

theorem exact_prices (h:2≤n) (t:2≤i) :
    units n (direct i)=(n:Int)+i+1 ∧ units n helper=(n:Int)+1 ∧ units n (extend i)=(n:Int)+3 := by
  obtain ⟨b,c,_⟩:=direct_price h t
  obtain ⟨d,e,_⟩:=seed_price h
  obtain ⟨f,g,_⟩:=ext_price h t
  unfold units
  omega

theorem total_perm {f:Cell→Int} {l q:Net} (h:l.Perm q) : total f l=total f q := by
  induction h with
  | nil=>rfl
  | cons _ _ ih=> simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega
  | swap => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ a b=>exact a.trans b

#print axioms exact_prices
end WordBits

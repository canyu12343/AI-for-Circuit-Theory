import GaAsk

namespace Fixed.Tri

variable {m i j x y n l : Nat}

private theorem six (hi : i<2*m) (a : Inc (ask m i) x n) :
    n=d m i ∨ n=h m i ∨ n+d m i=s m i ∨ n=s m i ∨
    n+d m i=s m i+h m i ∨ n=s m i+h m i := by
  have v := tag_order hi hi
  have b := d_pos m i
  simp only [Inc,ask,List.mem_cons,List.not_mem_nil,or_false] at a
  omega

def a1 (m : Nat) := (200+150*m)*Q
def a2 (m : Nat) := (600+330*m)*Q
def a3 (m : Nat) := (950+450*m)*Q
def a4 (m : Nat) := (1100+550*m)*Q
def a5 (m : Nat) := (1450+750*m)*Q

private theorem windows (hi : i<2*m) :
    d m i+128<a1 m ∧ a1 m≤h m i ∧ h m i+128<a2 m ∧
    a2 m+d m i≤s m i ∧ s m i+128<a3 m+d m i ∧
    a3 m≤s m i ∧ s m i+128<a4 m ∧
    a4 m+d m i≤s m i+h m i ∧ s m i+h m i+128<a5 m+d m i ∧
    a5 m≤s m i+h m i := by
  unfold a1 a2 a3 a4 a5 d s h Q
  omega

theorem geo_parts (hi : i<2*m) (a : Inc (ask m i) x n) :
    (n+128<a1 m ∧ n=d m i) ∨
    (a1 m≤n ∧ n+128<a2 m ∧ n=h m i) ∨
    (a2 m≤n ∧ n+128<a3 m ∧ n+d m i=s m i) ∨
    (a3 m≤n ∧ n+128<a4 m ∧ n=s m i) ∨
    (a4 m≤n ∧ n+128<a5 m ∧ n+d m i=s m i+h m i) ∨
    (a5 m≤n ∧ n=s m i+h m i) := by
  obtain ⟨p,q,r,t,u,v,w,y,z,b⟩ := windows hi
  rcases six hi a with h|h|h|h|h|h
  · exact .inl ⟨by omega,h⟩
  · exact .inr (.inl ⟨by omega,by omega,h⟩)
  · exact .inr (.inr (.inl ⟨by omega,by omega,h⟩))
  · exact .inr (.inr (.inr (.inl ⟨by omega,by omega,h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,h⟩))))
  exact .inr (.inr (.inr (.inr (.inr ⟨by omega,h⟩))))

end Fixed.Tri

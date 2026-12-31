import GpGeoCross
import GpGeoWindows
import GaAsk
namespace Fixed.Tri
variable {m i j x y n l : Nat}
theorem ask_diff (hi : i<2*m) (hj : j<2*m)
    (a : Inc (ask m i) x n) (b : Inc (ask m j) y l)
    (h1 : n≤l+128) (h2 : l≤n+128) : i=j := by
  have p := geo_parts hi a
  have q := geo_parts hj b
  have order : a1 m<a2 m ∧ a2 m<a3 m ∧ a3 m<a4 m ∧ a4 m<a5 m := by
    unfold a1 a2 a3 a4 a5 Q
    omega
  clear a b hi hj
  rcases p with ⟨_,p⟩|⟨_,_,p⟩|⟨_,_,p⟩|⟨_,_,p⟩|⟨_,_,p⟩|⟨_,p⟩ <;>
    rcases q with ⟨_,q⟩|⟨_,_,q⟩|⟨_,_,q⟩|⟨_,_,q⟩|⟨_,_,q⟩|⟨_,q⟩ <;> try omega
  · apply Classical.byContradiction; intro ne
    have z := d_distinct m ne
    unfold c Q at z
    omega
  · unfold h Q at p q;omega
  · exact geo_cross0 p q h1 h2
  · unfold s Q at p q;omega
  · exact geo_cross1 p q h1 h2
  unfold s h Q at p q
  omega

#print axioms ask_diff
end Fixed.Tri

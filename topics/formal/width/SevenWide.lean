import SevenDirect
namespace Safe.Seven
open Gap Safe.Dual

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

variable {F : Int} {T basis : List Int} {forced : List Event} {known : Int → Prop}
  {prior used : Int → Int → Prop}

theorem Forced_k (lay : Layout J a B C d basis forced)
    (inF : y∈forced.map Prod.snd) : y∈[a,B,C,d] := by
  rcases lay with ⟨-,e⟩|⟨-,e⟩|⟨x,y,_,_,five⟩
  · simp [e] at inF; simp [inF]
  · simp [e] at inF; simp [inF]
  rcases five with e|e|e|e|e <;> rw [e] at inF <;> simp at inF ⊢ <;> grind

theorem sm_increase (x : Int) (sm : Small M x) (le : M≤H) : Small H x :=
  ⟨sm.1,Int.lt_of_lt_of_le sm.2.1 le,sm.2.2⟩

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem starting (hh : 5≤h) (sf : Signed f F) (pf : 0<F)
    (sT : ∀ x∈T, Small M x) (ha : a∈T)
    (lay : Layout J a B C d basis forced)
    (hist : History J T basis forced prior used) (root : known 1) (init : ∀ x∈basis, known x)
    (cl : Closed T F g known) : known a ∧ known F := by
  have known_ab : known a → known B → known a ∧ known F := by
    intro ka kb
    exact ⟨ka,(z.directB hh sf pf).use cl root kb (.inr (.inl rfl))⟩
  rcases lay with ⟨b1,_⟩|⟨b1,_⟩|⟨x,y,b1,gate,_⟩
  · exact known_ab (init _ (by simp [b1])) (init _ (by simp [b1]))
  · exact known_ab (init _ (by simp [b1])) (init _ (by simp [b1]))
  have mx : x∈basis := by simp [b1]
  have my : y∈basis := by simp [b1]
  rcases z.directPair hh sf pf (sT _ (hist.start x mx)) (sT _ (hist.start y my)) gate with
      ⟨lx,ly⟩|⟨ly,lx⟩
  · exact ⟨lx.rev.use cl root (init _ mx) (.inl ha),
      ly.rev.use cl root (init _ my) (.inr (.inl rfl))⟩
  exact ⟨ly.rev.use cl root (init _ my) (.inl ha),
      lx.rev.use cl root (init _ mx) (.inr (.inl rfl))⟩

theorem wide (hh : 5≤h) : Handles M J H a B C d := by
  intro T sT _ ha hb hc hd basis forced prior used lay hist
  let F := (f.natAbs:Int)
  have sf := sign_odd z.oddF
  have pf : 0<F := by have := z.fNon;unfold F;omega
  have hf : Small M F := ⟨pf,by have := z.smallF; unfold F;omega,abs_odd sf z.oddF⟩
  have mh := Int.le_of_lt (Int.lt_of_le_of_lt z.mid z.top)
  refine ⟨F,g,sm_increase _ hf mh,sm_increase _ z.gSmall mh,?_⟩
  intro known root init cl y goal _
  obtain ⟨ka,kf⟩ := z.starting hh sf pf sT ha lay hist root init cl
  have kb := (z.directB hh sf pf).rev.use cl root kf (.inl hb)
  have kg := (z.directA hh).use cl root ka (.inr (.inr rfl))
  have kc := cl _ _ _ kb kf (.inl hc) (z.directC sf pf)
  have kd := cl _ _ _ ka kg (.inl hd) z.directD
  rcases goal with fixed|⟨x,extra⟩
  · have t := Forced_k lay fixed
    simp at t
    rcases t with e|e|e|e <;> subst y <;> assumption
  obtain ⟨mx,my,_,gate,_⟩ := hist.extra _ _ extra
  rcases z.directPair hh sf pf (sT _ mx) (sT _ my) gate with ⟨_,ly⟩|⟨ly,_⟩
  · exact ly.use cl root kf (.inl my)
  exact ly.use cl root ka (.inl my)

end Frame

def Narrow := ∀ {w p r s u h i τ : Nat} {M J H a B C d b c η f g q : Int},
    Frame w M J H a B C d b c η p r s u f h i q τ g → h≤4 → Handles M J H a B C d

theorem reduction (finite : Narrow) : Classification := by
  intro w M J H a B C d b c η p r s z
  rcases z.cases with l|l|l|⟨u,f,h,i,q,k⟩
  · exact .inl l
  · exact .inr (.inl l)
  · exact .inr (.inr (.inl l))
  obtain ⟨τ,g,tt,gt,og,eg⟩ := k.eqG
  have fr : Frame w M J H a B C d b c η p r s u f h i q τ g := ⟨k,tt,gt,og,eg⟩
  refine .inr (.inr (.inr ?_))
  rcases (show h≤4 ∨ 5≤h by omega) with l|l
  · exact finite fr l
  exact fr.wide l
#print axioms reduction
end Safe.Seven

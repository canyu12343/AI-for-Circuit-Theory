import DualBasic
namespace Safe.Dual
open Gap

variable {w p r : Nat} {a b c d e f h x y J H M u v : Int}

theorem gap_shift (le : 1≤p) (lt : p<r) : (2:Int)^p+2≤2^r := by
  have := up le
  have k := up (show p+1≤r from lt)
  rw [Int.pow_succ] at k
  omega

theorem inJ_unique (z : Scene M J H) (sa : Small M a) (sb : Small M b)
    (g : Input H J a) (k : Input H J b) : a=b := by
  obtain ⟨p,hp,u,su,h⟩ := g
  obtain ⟨r,hr,v,sv,e⟩ := k
  obtain ⟨u1,u2⟩ := su.bounds sa
  obtain ⟨v1,v2⟩ := sv.bounds sb
  have m := z.middle
  have a0 := sa.1
  have b0 := sb.1
  rcases Nat.lt_trichotomy p r with l|eq|l
  · have g := Int.mul_le_mul_of_nonneg_right (gap_shift hp l) (by omega : 0≤J)
    rw [Int.add_mul] at g;omega
  · subst p;unfold Signed at *;omega
  · have g := Int.mul_le_mul_of_nonneg_right (gap_shift hr l) (by omega : 0≤J)
    rw [Int.add_mul] at g;omega

def Both (M J H : Int) :=
  (∃ a, Small M a ∧ Plus H J a) ∧ ∃ b, Small M b ∧ Minus H J b

theorem plus_unique (sa : Small M a) (sb : Small M b)
    (g : Plus H J a) (k : Plus H J b) : a=b := by
  obtain ⟨p,_,ep⟩ := g;obtain ⟨r,_,er⟩ := k
  exact core_eq sa sb (ep.symm.trans er)

theorem minus_unique (sa : Small M a) (sb : Small M b)
    (g : Minus H J a) (k : Minus H J b) : a=b := by
  obtain ⟨p,_,ep⟩ := g;obtain ⟨r,_,er⟩ := k
  exact core_eq sa sb (ep.symm.trans er)

theorem mix_unique (one : ¬Both M J H) (sa : Small M a) (sb : Small M b)
    (g : Mix H J a) (k : Mix H J b) : a=b := by
  rcases g with g|g <;> rcases k with k|k
  · exact plus_unique sa sb g k
  · exact (one ⟨⟨a,sa,g⟩,b,sb,k⟩).elim
  · exact (one ⟨⟨b,sb,k⟩,a,sa,g⟩).elim
  · exact minus_unique sa sb g k

theorem odd_remove (odd : IsOdd J) (dvd : J ∣ 2^p*x) : J ∣ x := by
  induction p with
  | zero => simpa using dvd
  | succ p ih =>
    rw [Int.pow_succ] at dvd
    obtain ⟨k,hk⟩ := dvd
    obtain ⟨a,ha⟩ := odd
    apply ih
    refine ⟨2^p*x-a*k,?_⟩
    have eq : k=2*(2^p*x-a*k) := by grind
    have h : 2*(2^p*x)=2*(J*(2^p*x-a*k)) := by
      calc
        _ = J*k := by grind
        _ = 2*(J*(2^p*x-a*k)) := by exact
          (congrArg (fun v => J*v) eq).trans (by grind)
    omega

theorem repeated (z : Scene M J H) (g : Gate J J H) : J ∣ H := by
  have mj := z.middle
  have big := z.big
  have jh := z.above
  have claim (h : Sc J J H) : J ∣ H := by
    obtain ⟨p,hp,e⟩ := h
    have := Int.mul_pos (positive p) (show 0<J by omega)
    rcases e with e|e|e
    · exact ⟨2^p-1,by grind⟩
    · omega
    · exact ⟨2^p+1,by grind⟩
  rcases g with k|k|⟨p,hp,e⟩
  · exact claim k
  · exact claim k
  · have := Int.mul_le_mul_of_nonneg_right (up hp) (show 0≤H by omega)
    omega

theorem no_mix_after_double (z : Scene M J H) (g : Gate J J H)
    (sm : Small M a) (edge : Gate H J a) : False := by
  obtain ⟨t,ht⟩ := repeated z g
  have dv : J∣a := by
    rcases cross z sm edge with ⟨p,_,u,su,e⟩|⟨p,_,e⟩|⟨p,_,e⟩
    · rcases su with rfl|rfl
      · exact ⟨t-2^p,by grind⟩
      · exact ⟨2^p-t,by grind⟩
    · exact odd_remove (p:=p) z.midodd ⟨t+1,by grind⟩
    · exact odd_remove (p:=p) z.midodd ⟨t-1,by grind⟩
  have := Int.le_of_dvd sm.1 dv
  have := sm.2.1
  have := z.middle
  omega

def Pair (M J H a b : Int) := Allowed M J a ∧ Allowed M J b ∧ Gate a b H
def Anchors (M H a b : Int) := Small M a ∧ Small M b ∧ Gate a b H
def Double (J a b:Int) := a=J ∧ b=J
def With (M J : Int) (E : Int→Prop) (a b : Int) :=
  ∃ x, Small M x ∧ Same J x a b ∧ E x
def Single (M J H : Int) (P : Int→Int→Prop) :=
  ∀ a b c d, Pair M J H a b → Pair M J H c d → P a b → P c d → Same a b c d

theorem pigeon {P Q:Int→Int→Prop} (three : Three M J H)
    (p : Single M J H P) (q : Single M J H Q)
    (cover : ∀ a b, Pair M J H a b → P a b ∨ Q a b) : False := by
  obtain ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,ab,cd,ef,n₁,n₂,n₃⟩ := three
  have x : Pair M J H a b := ⟨ha,hb,ab⟩
  have y : Pair M J H c d := ⟨hc,hd,cd⟩
  have z : Pair M J H e f := ⟨he,hf,ef⟩
  have split₁ := cover a b x
  have split₂ := cover c d y
  have split₃ := cover e f z
  unfold Single at *
  grind

theorem shape (g : Pair M J H a b) :
    Anchors M H a b ∨ Double J a b ∨ With M J (Gate H J) a b := by
  obtain ⟨i,j,g⟩ := g
  rcases i with sa|rfl <;> rcases j with sb|rfl
  · exact .inl ⟨sa,sb,g⟩
  · exact .inr (.inr ⟨a,sa,.inr ⟨rfl,rfl⟩,gate_pivot g.swap⟩)
  · exact .inr (.inr ⟨b,sb,.inl ⟨rfl,rfl⟩,gate_pivot g⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)

theorem uniqueA (base : M=2^w) (z : Scene M J H) :
    Single M J H (Anchors M H) := by
  rintro a b c d _ _ ⟨sa,sb,g⟩ ⟨sc,sd,k⟩
  exact anchor_unique base z.big z.sq sa sb sc sd g k

theorem uniqueD : Single M J H (Double J) := by
  rintro a b c d _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

theorem uniqueWith {E : Int→Prop} (uniq : ∀ {a b}, Small M a → Small M b → E a → E b → a=b) :
    Single M J H (With M J E) := by
  rintro a b c d _ _ ⟨x,sx,t,e⟩ ⟨y,sy,u,f⟩
  have := uniq sx sy e f
  unfold Same at *
  grind

theorem classify_shape (base : M=2^w) (z : Scene M J H) (three : Three M J H)
    (one : ¬Both M J H) :
    (∃ a b, Anchors M H a b) ∧
    (∃ c, Small M c ∧ Input H J c) ∧ (∃ d, Small M d ∧ Mix H J d) := by
  have ua := uniqueA base z
  have ui : Single M J H (With M J (Input H J)) := uniqueWith (inJ_unique z)
  have um : Single M J H (With M J (Mix H J)) := uniqueWith (mix_unique one)
  have nd : ¬Gate J J H := by
    intro g
    apply pigeon three ua uniqueD
    intro a b p
    rcases shape p with an|dd|⟨c,sc,_,gc⟩
    · exact .inl an
    · exact .inr dd
    · exact (no_mix_after_double z g sc gc).elim
  have cv (a b : Int) (k : Pair M J H a b) :
      Anchors M H a b ∨ With M J (Input H J) a b ∨ With M J (Mix H J) a b := by
    rcases shape k with an|⟨e,f⟩|⟨c,sc,s,g⟩
    · exact .inl an
    · subst a; subst b; exact (nd k.2.2).elim
    rcases cross z sc g with i|m
    · exact .inr (.inl ⟨c,sc,s,i⟩)
    · exact .inr (.inr ⟨c,sc,s,m⟩)
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction;intro miss
    apply pigeon three ui um
    intro a b k
    exact (cv a b k).resolve_left (fun t => miss ⟨a,b,t⟩)
  · apply Classical.byContradiction;intro miss
    apply pigeon three ua um
    intro a b k
    rcases cv a b k with a|⟨c,sc,_,g⟩|m
    · exact .inl a
    · exact (miss ⟨c,sc,g⟩).elim
    · exact .inr m
  · apply Classical.byContradiction;intro miss
    apply pigeon three ua ui
    intro a b k
    rcases cv a b k with a|i|⟨c,sc,_,g⟩
    · exact .inl a
    · exact .inr i
    · exact (miss ⟨c,sc,g⟩).elim

end Safe.Dual

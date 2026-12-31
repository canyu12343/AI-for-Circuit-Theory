import SevenGraphHistory
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}


theorem Frame.layout (f:Frame M J H T L r) (e:Ends L r H J a B C d x y z)
    (ma:a∈T) (mb:B∈T) (mc:C∈T) (md:d∈T) :
    ∃basis forced, Layout J a B C d basis forced ∧ Aligned T L r H J basis forced := by
  have need (u:Int) (m:u∈T) : Must L r H u ↔ u=x ∨ u=y ∨ u=z :=
    ⟨fun k=>(e.act u).mp (.inr k),fun k=>((e.act u).mpr k).resolve_left (f.notH m)⟩
  have initial (p:x∈T ∨ x=H) (q:y∈T ∨ y=H) (t:z∈T ∨ z=H) :
      ∃h k,Gate h k J ∧ ∀v∈[h,k],v∈T ∧ r v<r J := by
    apply f.pair
    have nh:=Int.ne_of_lt f.above
    have notj (u:Int) (m:u∈T ∨ u=H):J≠u :=
      m.elim (fun a=>Ne.symm (f.notJ a)) (fun a=>fun eq=>nh (eq.trans a))
    intro h
    rcases (e.act J).mp (.inr h) with u|u|u
    · exact notj _ p u
    · exact notj _ q u
    exact notj _ t u
  have xy:=e.xy;have xz:=e.xz;have yz:=e.yz
  rcases e.kind with ⟨hx,pa,pb,directions⟩|⟨hy,pj,pc,hz,pd,directions⟩|⟨hz,pj,pd,hy,pc,directions⟩
  · rcases directions with ⟨hy,hz,pc,pj,pd⟩|⟨hy,hz,pd,pj,pc⟩|⟨hy,hz,pc,pd,_,_⟩
    · refine ⟨[a,B,C],[([],d)],.inl ⟨rfl,rfl⟩,?_,?_,by simp,?_⟩
      · simp [ma,mb,mc];omega
      · simp [md,pd]
      intro u hu
      have :=f.notH hu;have:=f.notJ hu
      rw [need _ hu];simp;omega
    · refine ⟨[a,B,d],[([],C)],.inr (.inl ⟨rfl,rfl⟩),?_,?_,by simp,?_⟩
      · simp [ma,mb,md];omega
      · simp [mc,pc]
      intro u hu
      have :=f.notH hu;have:=f.notJ hu
      rw [need _ hu];simp;omega
    obtain ⟨h,k,g,start⟩:=initial (.inr hx) (.inl (hy.symm ▸ mc)) (.inl (hz.symm ▸ md))
    refine ⟨[h,k],[([a,B],C),([a,B],d)],.inr (.inr ⟨_,_,rfl,g,.inl rfl⟩),start,?_,?_,?_⟩
    · have late:=e.cy.2.2
      have other:=e.dz.2.2
      simp [ma,mb,mc,md,pc,pd]
      omega
    · simp;omega
    intro u hu
    have:=f.notH hu
    rw [need _ hu];simp;omega
  · rcases directions with ⟨hx,pb,ph⟩|⟨hx,pa,ph⟩
    · obtain ⟨h,k,g,start⟩:=initial (.inl (hx.symm ▸ ma)) (.inr hy) (.inl (hz.symm ▸ md))
      refine ⟨[h,k],[([C,B],a),([C],d)],.inr (.inr ⟨_,_,rfl,g,.inr (.inr (.inr (.inl rfl)))⟩),
        start,?_,?_,?_⟩
      · simp [ma,mb,mc,md,pb];omega
      · simp;omega
      intro u hu
      have:=f.notH hu
      rw [need _ hu];simp;omega
    obtain ⟨h,k,g,start⟩:=initial (.inl (hx.symm ▸ mb)) (.inr hy) (.inl (hz.symm ▸ md))
    refine ⟨[h,k],[([C,a],B),([C],d)],.inr (.inr ⟨_,_,rfl,g,.inr (.inl rfl)⟩),start,?_,?_,?_⟩
    · simp [ma,mb,mc,md,pa];omega
    · simp;omega
    intro u hu
    have:=f.notH hu
    rw [need _ hu];simp;omega
  rcases directions with ⟨hx,pb,ph⟩|⟨hx,pa,ph⟩
  · obtain ⟨h,k,g,start⟩:=initial (.inl (hx.symm ▸ ma)) (.inl (hy.symm ▸ mc)) (.inr hz)
    refine ⟨[h,k],[([d,B],a),([d],C)],.inr (.inr ⟨_,_,rfl,g,.inr (.inr (.inr (.inr rfl)))⟩),
      start,?_,?_,?_⟩
    · simp [ma,mb,mc,md,pb];omega
    · simp;omega
    intro u hu
    have:=f.notH hu
    rw [need _ hu];simp;omega
  obtain ⟨h,k,g,start⟩:=initial (.inl (hx.symm ▸ mb)) (.inl (hy.symm ▸ mc)) (.inr hz)
  refine ⟨[h,k],[([d,a],B),([d],C)],.inr (.inr ⟨_,_,rfl,g,.inr (.inr (.inl rfl))⟩),
    start,?_,?_,?_⟩
  · simp [ma,mb,mc,md,pa];omega
  · simp;omega
  intro u hu
  have:=f.notH hu
  rw [need _ hu];simp;omega

#print axioms Frame.layout
end Safe.Seven.Graph

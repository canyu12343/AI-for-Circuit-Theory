import SevenGraphEnds
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

def Kind (r:Int→Nat) (H J a B C d x y z:Int) :=
  (x=H ∧ r a<r H ∧ r B<r H ∧
    ((y=J ∧ z=d ∧ r C<r J ∧ r H<r J ∧ r J<r d) ∨
     (y=C ∧ z=J ∧ r d<r J ∧ r H<r J ∧ r J<r C) ∨
     (y=C ∧ z=d ∧ r J<r C ∧ r J<r d ∧ r H<r C ∧ r H<r d))) ∨
  (y=H ∧ r J<r H ∧ r C<r H ∧ z=d ∧ r H<r d ∧
    ((x=a ∧ r B<r a ∧ r H<r a) ∨ (x=B ∧ r a<r B ∧ r H<r B))) ∨
  (z=H ∧ r J<r H ∧ r d<r H ∧ y=C ∧ r H<r C ∧
    ((x=a ∧ r B<r a ∧ r H<r a) ∨ (x=B ∧ r a<r B ∧ r H<r B)))

theorem Fired.root (e:Fired L r H a b H) : r a<r H ∧ r b<r H := by
  rcases e.2.2 with ⟨_,p,q⟩|⟨eq,h,_⟩|⟨eq,h,_⟩
  · exact ⟨p,q⟩
  · rw [eq] at h;omega
  rw [eq] at h;omega

theorem Fired.away (e:Fired L r H a b x) (ne:x≠H) :
    (x=a ∧ r H<r a ∧ r b<r a) ∨ (x=b ∧ r H<r b ∧ r a<r b) :=
  e.2.2.resolve_left (fun h=>ne h.1)

theorem Ends.kind (e:Ends L r H J a B C d x y z) : Kind r H J a B C d x y z := by
  rcases (e.act H).mp (.inl rfl) with h|h|h
  · obtain ⟨pa,pb⟩:=Fired.root (h.symm ▸ e.ax : Fired L r H a B H)
    refine .inl ⟨h.symm,pa,pb,?_⟩
    have ent:=e.cy.away (fun k=>e.xy (h.symm.trans k.symm))
    have enu:=e.dz.away (fun k=>e.xz (h.symm.trans k.symm))
    rcases ent with ⟨ey,hy,cy⟩|⟨ey,hy,cy⟩ <;> rcases enu with ⟨ez,hz,dz⟩|⟨ez,hz,dz⟩
    · exact (e.yz (ey.trans ez.symm)).elim
    · exact .inl ⟨ey,ez,cy,hy,dz⟩
    · exact .inr (.inl ⟨ey,ez,dz,hz,cy⟩)
    exact .inr (.inr ⟨ey,ez,cy,dz,hy,hz⟩)
  · obtain ⟨pj,pc⟩:=Fired.root (h.symm ▸ e.cy : Fired L r H J C H)
    have ena:=e.ax.away (fun k=>e.xy (k.trans h))
    have enu:=e.dz.away (fun k=>e.yz (h.symm.trans k.symm))
    rcases enu with ⟨_,lh,_⟩|⟨ez,lh,_⟩
    · exact (Nat.lt_asymm pj lh).elim
    exact .inr (.inl ⟨h.symm,pj,pc,ez,lh,ena.imp
      (fun v=>⟨v.1,v.2.2,v.2.1⟩) (fun v=>⟨v.1,v.2.2,v.2.1⟩)⟩)
  obtain ⟨pj,pd⟩:=Fired.root (h.symm ▸ e.dz : Fired L r H J d H)
  have ena:=e.ax.away (fun k=>e.xz (k.trans h))
  have ent:=e.cy.away (fun k=>e.yz (k.trans h))
  rcases ent with ⟨_,lh,_⟩|⟨ey,lh,_⟩
  · exact (Nat.lt_asymm pj lh).elim
  exact .inr (.inr ⟨h.symm,pj,pd,ey,lh,ena.imp
    (fun v=>⟨v.1,v.2.2,v.2.1⟩) (fun v=>⟨v.1,v.2.2,v.2.1⟩)⟩)

theorem Ends.impossible (e:Ends L r H J a B a B x y z) : False := by
  have := e.xy;have := e.xz
  rcases e.kind with ⟨_,_,_,p⟩|⟨_,_,_,_,_,p⟩|⟨_,_,_,_,_,p⟩
  · rcases p with p|p|p <;> omega
  · rcases p with p|p <;> omega
  rcases p with p|p <;> omega

theorem Ends.activeX (e:Ends L r H J a B C d x y z) : Active L r H x :=
  (e.act _).mpr (.inl rfl)
theorem Ends.activeY (e:Ends L r H J a B C d x y z) : Active L r H y :=
  (e.act _).mpr (.inr (.inl rfl))
theorem Ends.activeZ (e:Ends L r H J a B C d x y z) : Active L r H z :=
  (e.act _).mpr (.inr (.inr rfl))

theorem Frame.block (_f:Frame M J H T L r) (h:Active L r H y) (time:r H<r y)
    (ma:a∈L) (mb:b∈L) (na:a≠H) (nb:b≠H)
    (pa:r a<r y) (pb:r b<r y) (g:Gate a b y) : False := by
  have need:=h.resolve_left (fun e=>by rw [e] at time;omega)
  exact (need.2.2 _ ma _ mb pa pb g).elim na nb

theorem Frame.alias (f:Frame M J H T L r) (e:Ends L r H J a B C d x y z)
    (ma:a∈T) (mb:B∈T) (ga:Gate a B J) (gc:Gate B B C) (_gd:Gate a a d) : False := by
  have a' := f.included ma
  have b' := f.included mb
  have na := f.notH ma
  have nb := f.notH mb
  have nj:=Int.ne_of_lt f.above
  have jc:Gate J B a:=rev ga
  have ja:Gate J a B:=gate_pivot ga
  have late (pj:r J<r H)
      (pick:(x=a ∧ r B<r a ∧ r H<r a) ∨ (x=B ∧ r a<r B ∧ r H<r B)) : False := by
    rcases pick with ⟨h,lb,lh⟩|⟨h,la,lh⟩
    · exact f.block (h ▸ e.activeX) lh f.second b' nj nb (by omega) lb jc
    exact f.block (h ▸ e.activeX) lh f.second a' nj na (by omega) la ja
  rcases e.kind with ⟨_,pa,pb,directions⟩|⟨_,pj,_,_,_,p⟩|⟨_,pj,_,_,_,p⟩
  · rcases directions with ⟨h,_,_,gt,_⟩|⟨_,h,_,gt,_⟩|⟨h,_,_,_,gt,_⟩
    · exact f.block (h ▸ e.activeY) gt a' b' na nb (by omega) (by omega) ga
    · exact f.block (h ▸ e.activeZ) gt a' b' na nb (by omega) (by omega) ga
    exact f.block (h ▸ e.activeY) gt b' b' nb nb (by omega) (by omega) gc
  · exact late pj p
  exact late pj p

#print axioms Ends.kind
#print axioms Frame.alias
end Safe.Seven.Graph

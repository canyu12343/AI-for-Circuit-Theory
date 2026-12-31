import SevenData
import DualGraph
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

/-- Chronological numbering of all labels, including the input. -/
structure Order (L:List Int) (r:Int→Nat) : Prop where
  root : 1∈L
  first : r 1=0
  inj : ∀x∈L,∀y∈L,r x=r y → x=y
  step : ∀y∈L,y≠1→∃a∈L,∃b∈L,r a<r y ∧ r b<r y ∧ Gate a b y

theorem schedule (c:Circuit l) (clean:Clean l) :
    ∃r, Order (1::l) r ∧ ∀x∈1::l,r x≤l.length := by
  induction c with
  | root =>
    exact ⟨fun _=>0,⟨by simp,rfl,by simp,by simp⟩,by simp⟩
  | @push p q t l _ mp mq g _ _ ih =>
    obtain ⟨r,o,bound⟩ := ih clean.tail
    let f (x:Int) := if x=t then l.length+1 else r x
    have nf := clean.fresh
    have eq {x:Int} (m:x∈1::l) : f x=r x :=
      by simp [f,show x≠t from fun e=>nf (e ▸ m)]
    have top : f t=l.length+1 := by simp [f]
    have lt {x:Int} (m:x∈1::l) : f x<f t := by
      rw [eq m,top]
      exact Nat.lt_succ_of_le (bound _ m)
    refine ⟨f,⟨List.mem_cons_self,(eq o.root).trans o.first,?_,?_⟩,?_⟩
    · intro x mx y my same
      by_cases xt:x=t
      · by_cases yt:y=t
        · exact xt.trans yt.symm
        have := lt (back my yt)
        rw [xt] at same
        omega
      have hx := back mx xt
      by_cases yt:y=t
      · have := lt hx
        rw [yt] at same
        omega
      have hy := back my yt
      rw [eq hx,eq hy] at same
      exact o.inj _ hx _ hy same
    · intro x mx ne
      by_cases xt:x=t
      · subst x
        exact ⟨p,through _ mp,q,through _ mq,lt mp,lt mq,g⟩
      have hx := back mx xt
      obtain ⟨a,ma,b,mb,la,lb,h⟩ := o.step _ hx ne
      exact ⟨a,through _ ma,b,through _ mb,by rwa [eq ma,eq hx],by rwa [eq mb,eq hx],h⟩
    intro x mx
    by_cases xt:x=t
    · rw [xt,top,List.length_cons];exact Nat.le_refl _
    have m := back mx xt
    rw [eq m,List.length_cons]
    exact Nat.le_succ_of_le (bound _ m)

def Must (L:List Int) (r:Int→Nat) (H y:Int) :=
  y∈L ∧ y≠1 ∧ ∀a∈L,∀b∈L,r a<r y→r b<r y→Gate a b y→a=H ∨ b=H

theorem alternative (m:y∈L) (ne:y≠1) (h:¬Must L r H y) :
    ∃a∈L,∃b∈L,r a<r y ∧ r b<r y ∧ Gate a b y ∧ a≠H ∧ b≠H := by
  apply Classical.byContradiction
  intro fail
  apply h
  refine ⟨m,ne,?_⟩
  intro a ma b mb la lb g
  by_cases x:a=H
  · exact .inl x
  by_cases y:b=H
  · exact .inr y
  exact (fail ⟨_,ma,_,mb,la,lb,g,x,y⟩).elim

structure Top (L:List Int) (r:Int→Nat) (H:Int) : Prop extends Order L r where
  hit : H∈L
  high : 1<H
  odd : IsOdd H
  low : ∀x∈L,x≠H→Small H x

theorem Top.source (o:Top L r H) :
    ∃a∈L,∃b∈L,r a<r H ∧ r b<r H ∧ Gate a b H :=
  o.step _ o.hit (by have:=o.high;omega)

theorem Top.side (o:Top L r H) (m:Must L r H y) :
    ∃x∈L,r H<r y ∧ r x<r y ∧ x≠H ∧ Gate H x y := by
  obtain ⟨a,ma,b,mb,pa,pb,g⟩ := o.step _ m.1 m.2.1
  have aux {b:Int} (mb:b∈L) (lh:r H<r y) (lb:r b<r y) (h:Gate H b y) :
      ∃x∈L,r H<r y ∧ r x<r y ∧ x≠H ∧ Gate H x y := by
    refine ⟨b,mb,lh,lb,?_,h⟩
    intro e
    have t:=o.low _ m.1 (fun f=>by rw [f] at lh;omega)
    exact twice_impossible t.1 t.2.2 t.2.1 o.odd (e ▸ h)
  rcases m.2.2 _ ma _ mb pa pb g with eq|eq
  · subst a;exact aux mb pa pb g
  subst b;exact aux ma pb pa g.swap

theorem Top.after (o:Top L r H) (m:Must L r H y) : r H<r y := by
  obtain ⟨_,_,h,_⟩ := o.side m
  exact h

theorem Top.ne (o:Top L r H) (m:Must L r H y) : y≠H := by
  intro e
  have :=o.after m
  rw [e] at this
  omega

theorem by_time {P:Int→Prop} (step:∀y∈L,(∀ x∈L,r x<r y→P x)→P y) :
    ∀y∈L,P y := by
  suffices ∀n:Nat,∀y∈L,r y<n→P y from fun y hy=>this (r y+1) y hy (by omega)
  intro n
  induction n with
  | zero => intro y _ lo;omega
  | succ n ih => exact fun y my ly=>step y my (fun x mx lx=>ih x mx (by omega))

#print axioms schedule
#print axioms Top.side
end Safe.Seven.Graph

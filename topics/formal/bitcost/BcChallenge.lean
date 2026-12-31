import BcBills
namespace WordBits
set_option maxHeartbeats 1900000
variable {a k n w R:Nat}

/-- A witness with k word adders, a cheaper witness of length k+1, and
    a lower bound against all graphs of length at most k. Only the witnesses
    are required to respect the coefficient and shift cutoffs. -/
def Beats (w k R:Nat) (T:List Int) (f:Cell→Int) : Prop :=
  T.Nodup ∧ 1∉T ∧ T.length=k ∧ (∀t∈T, 1<t ∧ t%2=1 ∧ t<2^w) ∧
  ∃s g:Net, Solves s T ∧ Fits s w ∧ s.length=k ∧ Solves g T ∧ Fits g w ∧ g.length=k+1 ∧
    0<total f g ∧ (∀q:Net,Solves q T→q.length≤k→
      q.length=k ∧ R*total f g<total f q)
-- n is the input parameter used by the price function f.

theorem shape (v:Valid a k) (b:a+2*k≤w+2) :
    ∀t∈targets a k,1<t ∧ t%2=1 ∧ t<2^w := by
  intro t h
  obtain ⟨i,hi,rfl⟩:=member h
  have:=v.large
  have:=large (show 2≤a+2*i by omega)
  exact ⟨by omega,odd (by omega),inside (by omega)⟩

theorem exact (hn:2≤n) (v:Valid a k) (hk:1≤k) (b:a+2*k≤w+2)
    (d:(R:Int)*improved a k n < baseline a k n) :
    Beats w k R (targets a k) (units n) := by
  obtain ⟨s,g⟩:=both v.large b
  have l:total (units n) (long a k)=improved a k n:=by
    obtain ⟨j,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
    exact long_cost hn v.large j
  refine ⟨nodup a k,v.away,count a k,shape v b,_,_,s.1,s.2.1,s.2.2,g.1,g.2.1,g.2.2,?_,?_⟩
  · rw [l,improved]
    have:=Int.mul_nonneg (show (0:Int)≤k+1 by omega) (show (0:Int)≤n by omega)
    omega
  intro q h z
  obtain ⟨e,u⟩:=bill hn v h z
  exact ⟨e,by rw [l,u];exact d⟩

theorem example16 :
    Beats 14 4 1 [255,1023,4095,16383] (units 15) ∧
    (∀q:Net,Solves q [255,1023,4095,16383]→q.length≤4→total (units 15) q=108) ∧
    total (units 15) (long 8 4)=94 := by
  have v:Valid 8 4:=⟨by decide,by decide,by decide⟩
  have e:(targets 8 4).Perm [255,1023,4095,16383]:=by
    have p:targets 8 4=[255,1023,4095,16383].reverse:=by decide +kernel
    rw [p];exact List.reverse_perm _
  have eq:∀q:Net,Solves q (targets 8 4)↔Solves q [255,1023,4095,16383]:=by
    intro q
    exact ⟨fun h=>⟨h.1,fun _ m=>h.2 (e.symm.subset m)⟩,fun h=>⟨h.1,fun _ m=>h.2 (e.subset m)⟩⟩
  have h:=exact (n:=15) (w:=14) (R:=1) (by decide) v (by decide) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,s,g,u,f,z,y,i,j,p,m⟩:=h
  refine ⟨⟨by decide,by decide,rfl,fun _ x=>shape v (by decide:8+2*4≤14+2) _ (e.symm.subset x),
    s,g,(eq _).mp u,f,z,(eq _).mp y,i,j,p,fun q t b=>m q ((eq _).mpr t) b⟩,?_,?_⟩
  · intro q t b
    exact (bill (n:=15) (by decide) v ((eq _).mpr t) b).2
  exact long_cost (a:=8) (n:=15) (by decide) (by decide) 3

#print axioms exact
#print axioms example16
end WordBits

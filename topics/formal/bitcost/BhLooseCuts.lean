import BhLooseRows
import BhLooseTrim

namespace LP.Loose
open WordBits WordBits.Lowpass WordBits.ByCase
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

variable {q s:Bool} {D:List Int} {x b:Int} {l:Net} {c:Cell}
    {f:Cell→Int} {H:List Nat} {w:Int→Int} {U:List Cut} {j:Int→Nat}

structure Evidence (q s:Bool) (D:List Int) (w:Int→Int) (U:List Cut) (j:Int→Nat) : Prop where
  nd:(1::D).Nodup
  small:D⊆paired
  check:Exhaust (1::D) (strengthened w U j)
  more:∀c:Cell,verifyAll c=true→extendedTest q s D w U c=true
  cuts:U.all (active D)=true
  free:∀z∈extra q,∀v∈U,z∉v.1

theorem add_extra {q s:Bool} {D:List Int} {w:Int→Int} {U:List Cut}
    (c:Cell) (hit:c.x∈extra q ∨ c.y∈extra q)
    (a:verifyAll c=true)
    (k:∀d,extendedTest true true augmented q26 cuts26 d=true→
      extendedTest true true paired q27 cuts27 d=true→
      extendedTest false false augmented q26 cuts26 d=true→
      extendedTest false true paired q27 cuts27 d=true→
      extendedTest q s D w U d=true) : extendedTest q s D w U c=true:=by
  have sub:extra q⊆extra false:=by cases q <;> decide +kernel
  have has:c.x∈extra false ∨ c.y∈extra false:=hit.imp (@sub _) (@sub _)
  rw [verifyAll,ite_eq_left has] at a
  simp only [Bool.and_eq_true_iff] at a
  exact k _ a.1.1.1 a.1.1.2 a.1.2 a.2

theorem evidence26 (q:Bool) : Evidence q q augmented q26 cuts26 eta26:=by
  refine ⟨labels26,by decide +kernel,all26,?_,active26,by cases q <;>decide +kernel⟩
  intro c t
  by_cases e:c.x∈extra q ∨ c.y∈extra q
  · exact add_extra c e t (by cases q <;> intros <;> assumption)
  rw [extendedTest];split
  · rfl
  rw [ite_eq_right (by intro h;exact e h.2.2.2)]

theorem evidence27 (q:Bool) : Evidence q true paired q27 cuts27 eta27:=by
  refine ⟨labels27,by decide +kernel,all27,?_,active27,by cases q <;>decide +kernel⟩
  intro c t
  by_cases e:c.x∈extra q ∨ c.y∈extra q
  · exact add_extra c e t (by cases q <;> intros <;> assumption)
  rw [extendedTest];split
  · rfl
  rw [ite_eq_right (by intro h;exact e h.2.2.2)]

theorem spare_label (a:Clean c) (m:dropped q c=true) : c.z∈extra q:=by
  have t:=(dropped_iff.mp m).1
  exact List.mem_map.mpr ⟨c.z.toNat,t,Int.toNat_of_nonneg (by have:=a.out.1;omega)⟩

theorem participants (p:Frame q l H) (pa:(labels (trim q l)).Perm D)
    (m:x∈1::labels l) : x∈expanded q D:=by
  rcases List.mem_cons.mp m with rfl|n
  · exact List.mem_cons_self
  apply List.mem_cons_of_mem
  rw [List.mem_append]
  obtain ⟨c,t,rfl⟩:=List.mem_map.mp n
  cases a:dropped q c
  · exact .inl (pa.subset (List.mem_map.mpr ⟨c,trim_iff.mpr ⟨t,a⟩,rfl⟩))
  exact .inr (spare_label (all_clean p.original.1 p.fit p.distinct c t) a)

theorem Ready.no_skip {L:Path} (r:Ready q H L) :
    ∀d∈L,skip H d.x d.y d.z=false:=by
  induction r with
  | nil=>simp
  | cons _ _ _ _ e ih=>
    intro d m
    rcases List.mem_cons.mp m with rfl|n
    · exact e
    exact ih d n

theorem keep_mem (m:c∈trim q l) : reduced c∈keep q l:=by
  induction l with
  | nil=>simp [trim] at m
  | cons a t ih=>
    rw [trim_cons] at m
    rw [keep];split
    · next h=>rw [ite_eq_left h] at m;exact ih m
    next h=>
      rw [ite_eq_right h] at m
      rcases List.mem_cons.mp m with rfl|x
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih x)

theorem no_skip (p:Frame q l H) (k:1027∉H) (m:c∈trim q l) :
    ¬(c.z=3 ∧ (c.x=1027 ∨ c.y=1027)):=by
  have h:=Ready.no_skip p.ready _ (keep_mem m)
  have e:H.contains 1027=false:=by simpa using k
  change skip H c.x.toNat c.y.toNat c.z.toNat=false at h
  simp only [skip,e] at h
  rintro ⟨z,x|y⟩
  · rw [z,x] at h;contradiction
  rw [z,y] at h
  simp at h

theorem no_bump (m:x∈1::paired) (q:Bool) : bump q x=0:=by
  have a:∀z∈1::paired,z∉extra q:=by cases q <;>decide +kernel
  exact ite_eq_right fun h=>a x m h.2

theorem offset_eq (m:Local c) (q:Bool) : value q c=offset c:=by
  have t:∀z∈1::paired,width z.toNat=span z:=by decide +kernel
  rw [value,offset,normalCarry,t _ m.x,t _ m.y,t _ m.z,no_bump m.x,no_bump m.y]
  simp

theorem Evidence.local_bound (E:Evidence q s D w U j) (p:Frame q l H)
    (pa:(labels (trim q l)).Perm D) (k:1027∉H) (m:c∈trim q l) :
    w c.z+contributions U c≤value q c ∧
      (s=true→(c.x∈extra q ∨ c.y∈extra q)→w c.z+contributions U c<value q c):=by
  have keep:=(trim_iff.mp m).1
  obtain ⟨a,x,y,_,nx,ny⟩:=inputs p.original.1 p.distinct keep
  have px:=participants p pa x
  have py:=participants p pa y
  have z:c.z∈D:=pa.subset (List.mem_map.mpr ⟨c,m,rfl⟩)
  have nr:c.z≠1:=fun h=>(List.nodup_cons.mp E.nd).1 (h ▸ z)
  by_cases read:c.x∈extra q ∨ c.y∈extra q
  · have sub:expanded q D⊆region:=by
      have u:extra q⊆extra false:=by cases q <;>decide +kernel
      intro v fd
      simp only [region,expanded,List.mem_cons,List.mem_append] at fd ⊢
      exact fd.imp id (fun h=>h.imp (@E.small _) (@u _))
    have f:=E.more c (all_extra.covers c a (sub px) (sub py)
      (sub (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl z)))) nr nx ny)
    rw [extendedTest,ite_eq_right (no_skip p k m),ite_eq_left ⟨px,py,z,read⟩,
      decide_eq_true_eq] at f
    exact ⟨f.1,fun h _=>f.2 h⟩
  have ok {v:Int} (m:v∈expanded q D) (n:v∉extra q) : v∈1::D:=by
    simp only [expanded,List.mem_cons,List.mem_append] at m
    exact List.mem_cons.mpr (m.imp id fun t=>t.resolve_right n)
  have dx:=ok px (fun n=>read (.inl n))
  have dy:=ok py (fun n=>read (.inr n))
  have lift {v:Int} (n:v∈1::D) : v∈1::paired:=
    List.mem_cons.mpr ((List.mem_cons.mp n).imp id (@E.small _))
  have core:Local c:=⟨a,lift dx,lift dy,List.mem_cons_of_mem _ (E.small z),nr,nx,ny⟩
  rw [offset_eq core]
  have h:=E.check.covers c a dx dy (List.mem_cons_of_mem _ z) nr nx ny
  have b:=of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  exact ⟨b,fun _ t=>(read t).elim⟩


theorem Evidence.zero (E:Evidence q s D w U j) (e:c.z∈extra q) :
    contributions U c=0:=by
  have h:=E.free _ e
  clear E
  induction U with
  | nil=>rfl
  | cons a U ih=>
    have n:=h a List.mem_cons_self
    have p:=ih (fun t m=>h t (List.mem_cons_of_mem _ m))
    change crosses a c+contributions U c=0
    rw [crosses,ite_eq_right (fun m=>n m.1),p,Int.zero_add]

theorem Evidence.total_cuts (E:Evidence q s D w U j) (h:∀c∈l,Clean c) :
    total (contributions U) (trim q l)=total (contributions U) l:=by
  apply Dead.equal
  intro t m e
  exact E.zero (spare_label (h _ m) e)

theorem Evidence.sum (E:Evidence q s D w U j) (p:Frame q l H)
    (pa:(labels (trim q l)).Perm D) (k:1027∉H)
    (h:∀c∈trim q l,b+value q c≤f c) :
    (D.length:Int)*b+((D.map w).sum+demand U)≤total f (trim q l) ∧
    (s=true→total f (trim q l)=(D.length:Int)*b+((D.map w).sum+demand U)→Untouched q l):=by
  have clean:=all_clean p.original.1 p.fit p.distinct
  have sub:D⊆labels l:=by
    intro z m
    obtain ⟨c,a,rfl⟩:=List.mem_map.mp (pa.symm.subset m)
    exact List.mem_map.mpr ⟨c,(trim_iff.mp a).1,rfl⟩
  have low:=all_cuts U p.original.1 sub E.cuts
  rw [←E.total_cuts clean] at low
  have local_price:∀c∈trim q l,b+w c.z+contributions U c≤f c:=by
    intro c m
    have:=h c m;have:=(E.local_bound p pa k m).1
    omega
  have len:=pa.length_eq
  rw [labels,List.length_map] at len
  have met:=add_labels w U local_price
  rw [len,prices_perm w pa] at met
  constructor
  · omega
  intro st eq c m a ma dr
  have extra_a:=spare_label (clean a ma) dr
  have no:c.x∉extra q ∧ c.y∉extra q:=by
    have sep:¬(c.x∈extra q ∨ c.y∈extra q):=by
      intro hit
      have more:=(E.local_bound p pa k m).2 st hit
      have hv:=h c m
      have strict:=strict_labels w U local_price ⟨c,m,by omega⟩
      rw [len,prices_perm w pa] at strict
      omega
    exact ⟨fun a=>sep (.inl a),fun a=>sep (.inr a)⟩
  exact ⟨fun e=>no.1 (e ▸ extra_a),fun e=>no.2 (e ▸ extra_a)⟩

#print axioms Evidence.sum
end LP.Loose

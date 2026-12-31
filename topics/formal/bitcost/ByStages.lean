import ByAll
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

variable {m h D:Nat}

/-- Synchronous word-level layers, with unit gate delay, zero-cost
    shifts and unrestricted fan-out. The labels of optimal graphs are
    distinct, so one layer assignment per coefficient suffices. -/
def Staged (l:Net) (D:Nat) : Prop :=
  ∃s:Int→Nat,s 1=0 ∧ ∀c∈l,max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤D

def Depth (l:Net) (D:Nat) : Prop :=
  Staged l D ∧ ∀h:Nat,Staged l h→D≤h

theorem stage_perm (p:l.Perm t) : Staged l D↔Staged t D:=by
  exact ⟨fun ⟨s,z,r⟩=>⟨s,z,fun c m=>r c (p.symm.subset m)⟩,
    fun ⟨s,z,r⟩=>⟨s,z,fun c m=>r c (p.subset m)⟩⟩

theorem depth_perm (p:l.Perm t) : Depth l D↔Depth t D:=by
  exact ⟨fun ⟨s,r⟩=>⟨(stage_perm p).mp s,fun h m=>r h ((stage_perm p).mpr m)⟩,
    fun ⟨s,r⟩=>⟨(stage_perm p).mpr s,fun h m=>r h ((stage_perm p).mp m)⟩⟩

theorem Depth.unique (p:Depth l D) (q:Depth l h) : D=h:=
  Nat.le_antisymm (p.2 h q.1) (q.2 D p.1)

def levels (b:Nat) (z:Int) : Nat :=
  if z=1 then 0 else if z=3 then 1 else 1+(max (span z-b) (b-span z))/2

def distance (m i:Nat) := max (i-m) (m-i)
def height (k m:Nat) := 1+max m (k-1-m)

theorem levels_M (b:Nat) (hi:3≤i) :
    levels b (M i)=1+(max (i-b) (b-i))/2:=by
  have f:M i≠1:=fun e=>by have:=M_eq1 e;omega
  have g:M i≠3:=fun e=>by have:=M_eq3 e;omega
  rw [levels,ite_eq_right f,ite_eq_right g,span_M (by omega)]

theorem route_levels (ha:6≤a) (hm:m<k) (hi:i<k) :
    let s:=levels (a+2*m)
    let c:=route (a+2*m) (a+2*i)
    max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤height k m:=by
  dsimp only
  have root:levels (a+2*m) 1=0:=by simp [levels]
  have seed:levels (a+2*m) 3=1:=by simp [levels]
  rw [route_out _ (by omega),levels_M _ (by omega)]
  unfold route height
  split
  · simp only [direct,root];omega
  split
  · simp only [extend,seed,levels_M _ (show 3≤a+2*i-2 by omega)]
    omega
  simp only [down,seed,levels_M _ (show 3≤a+2*i+2 by omega)]
  omega

theorem centered_staged (v:Valid a k) (ha:6≤a) (hk:3≤k)
    (hw:w+2=a+2*k) (hn:w≤n) (hm:m<k) :
    Staged (centered a k m) (height k m):=by
  obtain ⟨s,t⟩:=centered_match v ha hk hw hn hm
  refine ⟨levels (a+2*m),by simp [levels],?_⟩
  intro c mem
  rcases t.all c mem with rfl|⟨j,hj,rfl⟩
  · simp [levels,helper,height]
  have:=hj.1
  have out:M j∈labels (centered a k m):=List.mem_map.mpr ⟨_,mem,route_out _ (by omega)⟩
  rcases List.mem_cons.mp (s.labels_perm.subset out) with e|e
  · have:=M_eq3 e;omega
  obtain ⟨i,hi,eq⟩:=member e
  rw [M_inj eq]
  exact route_levels ha hm hi

theorem route_available (v:Valid a k) (ha:6≤a) (hk:3≤k)
    (hw:w+2=a+2*k) (hn:w≤n) (hm:m<k) (hi:i<k) :
    route (a+2*m) (a+2*i)∈centered a k m:=by
  have co:=(centered_match v ha hk hw hn hm).2
  exact co.member (by omega) ha ((centered_built ha hw hn hm).covers i hi)

theorem stages_lower (s:Int→Nat) (hm:m<k) (ha:6≤a)
    (r:∀i:Nat,i<k→let c:=route (a+2*m) (a+2*i)
                  max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤D) :
    height k m≤D:=by
  have step:∀d i:Nat,i<k→m≤i+d→i≤m+d→
      1+distance m i≤s (M (a+2*i)) ∧ s (M (a+2*i))≤D:=by
    intro d
    induction d with
    | zero=>
      intro i hi lo up
      have cur:=r i hi
      dsimp only at cur
      rw [route_out _ (by omega)] at cur
      unfold distance;omega
    | succ d ih=>
      intro i hi lo up
      have cur:=r i hi
      dsimp only at cur
      rw [route_out _ (by omega)] at cur
      rcases Nat.lt_trichotomy m i with right|eq|left
      · have prior:=ih (i-1) (by omega) (by omega) (by omega)
        rw [route,ite_eq_right (by omega),ite_eq_left (by omega)] at cur
        simp only [extend,show a+2*i-2=a+2*(i-1) by omega] at cur
        unfold distance at prior ⊢
        omega
      · unfold distance;omega
      have prior:=ih (i+1) (by omega) (by omega) (by omega)
      rw [route,ite_eq_right (by omega),ite_eq_right (by omega)] at cur
      simp only [down,show a+2*i+2=a+2*(i+1) by omega] at cur
      unfold distance at prior ⊢
      omega
  have bottom:=step k 0 (by omega) (by omega) (by omega)
  have top:=step k (k-1) (by omega) (by omega) (by omega)
  unfold distance at bottom top
  unfold height;omega

theorem centered_depth (v:Valid a k) (ha:6≤a) (hk:3≤k)
    (hw:w+2=a+2*k) (hn:w≤n) (hm:m<k) :
    Depth (centered a k m) (height k m):=by
  refine ⟨centered_staged v ha hk hw hn hm,?_⟩
  rintro D ⟨s,_,r⟩
  exact stages_lower s hm ha (fun _ hi=>r _ (route_available v ha hk hw hn hm hi))

#print axioms centered_depth

end WordBits.ByCase

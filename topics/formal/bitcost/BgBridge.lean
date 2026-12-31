import BgExhaust
import BzPair
namespace LP
open WordBits WordBits.Lowpass

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def carry8 (c:Cell) :=
  if width c.x.toNat+c.p<width c.z.toNat+c.r ∧ width c.y.toNat<width c.z.toNat+c.r then 1 else 0

def reduced (c:Cell) : Step :=
  ⟨c.x.toNat,c.y.toNat,c.z.toNat,normalGain c,carry8 c⟩

def subgroup (nine:Bool) := if nine then E9 else E8

def dropped (nine:Bool) (c:Cell) :=
  (subgroup nine).contains c.z.toNat && (c.z.toNat != 1027 || c.y.toNat==3)

def keep (nine:Bool) : Net→Path
  | []=>[]
  | c::t=>if dropped nine c then keep nine t else reduced c::keep nine t

def Distinct (l:Net) := (1::labels l).Nodup

structure Clean (c:Cell) : Prop extends Proper 11 11 c where
  notroot:c.z≠1
  xn:c.x≠c.z
  yn:c.y≠c.z

variable {c:Cell} {l t:Net} {q:Bool} {u:Int} {x:Nat} {H:List Nat}

theorem valid_tag (h:Good 11 u) : Tag u.toNat:=by
  have :=h.1; have:=h.2.1; have:=h.2.2
  unfold Tag; omega

theorem Clean.rep (s:Clean c) : Sound (reduced c):=by
  have x:=s.left.1
  have y:=s.right.1
  have z:=s.out.1
  have nx:=s.xn;have ny:=s.yn
  refine ⟨valid_tag s.left,valid_tag s.right,valid_tag s.out,?_,?_,?_,?_,?_⟩
  · change c.x.toNat≠c.z.toNat;omega
  · change c.y.toNat≠c.z.toNat;omega
  · change normalGain c≤11;rw [normalGain];split <;>have:=s.p <;>omega
  · change carry8 c≤1;rw [carry8];split <;>omega
  intro h
  change 0<normalGain c at h
  have ne:c.op≠.minusR:=by intro e;rw [normalGain,ite_eq_left e] at h;omega
  have eq:normalGain c=c.p:=ite_eq_right ne
  rw [eq] at h
  have ok:=s.ok
  have r:c.r=0:=(ok.1.resolve_right (by intro a;omega)).2
  have e:=ok.2.2.2
  rw [r,Int.pow_zero,Int.one_mul] at e
  have cast:((2^c.p*c.x:Int).toNat)=2^c.p*c.x.toNat:=by
    rw [Int.toNat_mul (Int.le_of_lt (pos _)) (by omega),Int.toNat_pow_of_nonneg (by decide)]
    rfl
  change dist c.z.toNat c.y.toNat=2^(normalGain c)*c.x.toNat ∧
    carry8 c=predCarry c.x.toNat c.y.toNat c.z.toNat (normalGain c)
  rw [eq,←cast,carry8,predCarry,r,Nat.add_zero]
  refine ⟨?_,rfl⟩
  have hp:=Int.mul_pos (pos c.p) (show 0<c.x by omega)
  unfold dist
  cases op:c.op <;> simp only [op,Op.apply] at e <;> first | contradiction | omega

theorem distinct_head (h:Distinct (c::t)) :
    c.z∉1::labels t ∧ Distinct t:=by
  simp only [Distinct,labels,List.map_cons,List.nodup_cons,List.mem_cons] at h ⊢
  grind

theorem all_clean (cl:Legal l) (fit:Fits l 11) (nd:Distinct l) : ∀c∈l,Clean c:=by
  induction cl with
  | base=>simp
  | @step c t old hx hy ok ih=>
    intro a m
    obtain ⟨nz,ndt⟩:=distinct_head nd
    rcases List.mem_cons.mp m with rfl|m
    · have zne:a.z≠1:=fun h=>nz (List.mem_cons.mpr (.inl h))
      have diff {u:Int} (p:u∈1::labels t) : u≠a.z:=fun e=>nz (e ▸ p)
      exact ⟨(Legal.step old hx hy ok).proper (by decide) (by decide) fit
        List.mem_cons_self,zne,diff hx,diff hy⟩
    exact ih fit.tail ndt a m

theorem dropped_iff : dropped q c=true ↔
    c.z.toNat∈subgroup q ∧ (c.z.toNat=1027→c.y.toNat=3):=by
  simp only [dropped,Bool.and_eq_true_iff,List.contains_iff_mem,Bool.or_eq_true_iff,
    bne_iff_ne,beq_iff_eq]
  grind

theorem out_keep : x∈outputs (keep q l) ↔ ∃c∈l,dropped q c=false ∧ c.z.toNat=x:=by
  induction l with
  | nil=>simp [outputs,keep]
  | cons c l ih=>
    rw [keep]
    cases k:dropped q c
    · rw [ite_eq_right (by decide : ¬false=true)]
      change x∈c.z.toNat::outputs (keep q l) ↔ _
      simp only [List.mem_cons,ih]
      grind
    rw [ite_eq_left rfl]
    rw [ih]
    simp only [List.mem_cons]
    grind

theorem split_keep (m:u∈labels l) :
    u.toNat∈outputs (keep q l) ∨ ∃c∈l,dropped q c=true ∧ c.z=u:=by
  obtain ⟨c,n,rfl⟩:=List.mem_map.mp m
  cases h:dropped q c
  · exact .inl (out_keep.mpr ⟨c,n,h,rfl⟩)
  exact .inr ⟨c,n,h,rfl⟩

theorem keep_label (cl:Legal l) (fit:Fits l 11) (m:x∈outputs (keep q l)) :
    (x:Int)∈labels l ∧ Tag x:=by
  obtain ⟨c,a,_,rfl⟩:=out_keep.mp m
  have y:c.z∈labels l:=List.mem_map.mpr ⟨c,a,rfl⟩
  have g:=cl.good fit y
  rw [Int.toNat_of_nonneg (show 0≤c.z by have:=g.1;omega)]
  exact ⟨y,valid_tag g⟩

theorem domain_nodup (cl:Legal l) (fit:Fits l 11) (nd:Distinct l) :
    (1::outputs (keep q l)).Nodup:=by
  have n:1∉outputs (keep q l):=fun h=>(List.nodup_cons.mp nd).1 (keep_label cl fit h).1
  refine List.nodup_cons.mpr ⟨n,?_⟩
  induction cl with
  | base=>exact .nil
  | @step c t old hx hy ok ih=>
    obtain ⟨nz,ndt⟩:=distinct_head nd
    have n1:1∉outputs (keep q t):=by
      intro h;apply n;rw [keep];split
      · exact h
      exact List.mem_cons_of_mem _ h
    have tt:=ih fit.tail ndt n1
    rw [keep];split
    · exact tt
    have ne:c.z.toNat∉outputs (keep q t):=by
      intro m
      have a:=(keep_label old fit.tail m).1
      rw [Int.toNat_of_nonneg (show 0≤c.z by have:=ok.2.1;omega)] at a
      exact nz (List.mem_cons_of_mem _ a)
    exact List.nodup_cons.mpr ⟨ne,tt⟩

end LP

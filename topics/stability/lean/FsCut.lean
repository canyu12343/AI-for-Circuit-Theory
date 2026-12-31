import FsProject

/- Remove paid bank outputs at the level of the formal circuit. Charging
   is by distinct prescribed Laurent polynomials, not by the number of
   distinct residues. In particular projected bank values may collide. -/
namespace FiniteShift
open RootThree Breakpoint
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2500

variable {p : Nat} [NeZero p] {G F : Cells} {E : List (State p)}
    {α q : Int} {N M k : Nat} {B : V} {z : Int} {P : Int → PolyZ}

/-- Only finite shifts, finite signs and length-p ternary vectors occur. -/
inductive Run (E : List (State p)) : List (State p) → Prop
  | root : Run E []
  | step {l : List (State p)} {u v : State p} (prior : Run E l)
      (hu : u ∈ E++l) (hv : v ∈ E++l) (s t : Bool) (j k : Fin p) :
      Run E (op s t j k u v::l)

/-- The observed output may differ by a signed rotation and by a
    constant vector, accounting for the cyclotomic relation. -/
def Matches (x y : State p) : Prop :=
  ∃ s : Bool, ∃ j : Fin p, ∃ c : Fin 3, ∀ i,
    y i=rem 3 (unit s * (x (subIdx i j)).val + (c.val:Int))

theorem Matches.refl (v : State p) : Matches v v := by
  refine ⟨false,rem p 0,rem 3 0,?_⟩
  intro i
  simp [subIdx,unit]

def Witness (E : List (State p)) (target : State p) (budget : Nat) : Prop :=
  ∃ l : List (State p), l.length≤budget ∧ Run E l ∧ ∃ v ∈ E++l, Matches v target

theorem origin_mem (tree : Formal G) : ([1]:Poly)∈G := by
  induction tree with
  | base => exact List.mem_cons_self
  | step _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem formal_cut (tree : Formal G) (start : origin p ∈ E)
    (avail : ∀ f∈F, ∃ v∈E, Represents α f v) :
    ∃ (l : List (State p)) (d : Cells), Run E l ∧ d.length+l.length=G.length ∧
      (∀ f∈F, f∈G → f∈d) ∧ ∀ f∈G, ∃ v∈E++l, Represents α f v := by
  induction tree with
  | base =>
    refine ⟨[],[[1]],.root,rfl,fun _ _ h=>h,?_⟩
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    exact ⟨_,List.mem_append_left _ start,Represents.one α⟩
  | @step L x y out a b prior hx hy ha hb eq nz ih =>
    obtain ⟨l,d,r,len,count,models⟩:=ih
    by_cases mark : out∈F
    · refine ⟨l,out::d,r,by simp only [List.length_cons];omega,?_,?_⟩
      · intro f m h
        rcases List.mem_cons.mp h with rfl|e
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (count _ m e)
      intro f h
      rcases List.mem_cons.mp h with rfl|e
      · obtain ⟨v,m,h⟩:=avail _ mark
        exact ⟨v,List.mem_append_left _ m,h⟩
      exact models _ e
    obtain ⟨u,mu,eu⟩:=models _ hx
    obtain ⟨v,mv,ev⟩:=models _ hy
    obtain ⟨s,t,j,k,e⟩:=eu.step ev ha hb eq
    refine ⟨_,d,.step r mu mv s t j k,by simp only [List.length_cons];omega,?_,?_⟩
    · intro f m h
      apply count _ m
      exact (List.mem_cons.mp h).resolve_left (fun a=>mark (a ▸ m))
    intro f m
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨_,List.mem_append_right _ List.mem_cons_self,e⟩
    obtain ⟨w,mw,ew⟩:=models _ h
    refine ⟨w,?_,ew⟩
    exact List.mem_append.mpr ((List.mem_append.mp mw).imp_right (List.mem_cons_of_mem _))

theorem lifted_value (P : PolyZ) (N : Nat) (q : Int) :
    Poly.test (lifted P N q) (fun _=>1)=atN P N := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
    simp only [lifted,packet,List.map_cons,Poly.test,Mon.test,Rat.mul_one,
      atN,evalPow,sigma_cons] at ih ⊢
    rw [ih]

theorem names_nodup (g : Int → Poly) (b : B.Nodup)
    (law : ∀ x∈B, Poly.test (g x) (fun _=>1)=(x:Rat)) : (B.map g).Nodup := by
  induction B with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp b
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih nd (fun y m=>law y (List.mem_cons_of_mem _ m))⟩
    intro h
    obtain ⟨u,m,e⟩:=List.mem_map.mp h
    have d:=law u (List.mem_cons_of_mem _ m)
    rw [e,law _ List.mem_cons_self] at d
    exact fresh ((Rat.intCast_inj.mp d).symm ▸ m)

/-- The final budget only pays for helpers and the one nonbank target. -/
theorem projected_witness (tree : Formal G) (inv : Inv p α q)
    (nd : (z::B).Nodup) (model : Table P (z::B) N M)
    (len : G.length≤(z::B).length+k+1)
    (covered : ∀ x∈z::B, lifted (P x) N q ∈ G) :
    Witness (origin p::B.map (fun x=>image p (N%2) (P x)))
      (image p (N%2) (P z)) (k+1) := by
  let g := fun x=>lifted (P x) N q
  let F : Cells := [1]::B.map g
  let E := origin p::B.map (fun x=>image p (N%2) (P x))
  have law : ∀ x∈B, Poly.test (g x) (fun _=>1)=(x:Rat) := by
    intro x m
    exact (lifted_value ..).trans (model.2 x (List.mem_cons_of_mem _ m)).2
  have ndF : F.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,names_nodup g (List.nodup_cons.mp nd).2 law⟩
    intro h
    obtain ⟨u,m,e⟩:=List.mem_map.mp h
    have w:=law _ m
    rw [e] at w
    have z0 : Poly.test [1] (fun _=>1)=((1:Int):Rat) := by
      change (1:Rat)*1+0=((1:Int):Rat)
      simp [Rat.add_zero]
    rw [z0] at w
    exact model.1 (List.mem_cons_of_mem _ ((Rat.intCast_inj.mp w).symm ▸ m))
  have avail : ∀ f∈F, ∃ v∈E, Represents α f v := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|m
    · exact ⟨_,List.mem_cons_self,Represents.one _⟩
    obtain ⟨u,t,rfl⟩:=List.mem_map.mp m
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,t,rfl⟩),image_lifted _ _ inv⟩
  obtain ⟨l,d,ok,eq,count,use⟩:=formal_cut tree (show origin p∈E from List.mem_cons_self) avail
  have sub : F ⊆ d := by
    intro f m
    apply count f m
    rcases List.mem_cons.mp m with rfl|mem
    · exact origin_mem tree
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp mem
    exact covered x (List.mem_cons_of_mem _ hx)
  have sz:=ndF.length_le_of_subset sub
  simp only [F,List.length_cons,List.length_map] at sz len
  obtain ⟨v,mv,hv⟩:=use _ (covered z List.mem_cons_self)
  have e:=hv.unique (image_lifted _ _ inv)
  refine ⟨l,by omega,ok,v,mv,?_⟩
  rw [←e]
  exact Matches.refl _

#print axioms formal_cut
#print axioms projected_witness
end FiniteShift

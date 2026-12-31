import SkGridSlots
import SkTrace

namespace Single

/-- An edge-indexed simple graph. Endpoints are positive column numbers,
    in increasing order on each edge. No coverage of isolated vertices is
    assumed. Only the first m entries of the two functions matter. -/
structure SimpleGraph where
  m : Nat
  cols : Nat
  first : Nat → Nat
  second : Nat → Nat
  nonempty : 1 ≤ m
  ends : ∀i,i<m → 0<first i ∧ first i<second i ∧ second i<cols
  distinct : ∀i,i<m → ∀j,j<m → first i=first j → second i=second j → i=j

namespace SimpleGraph
variable (G:SimpleGraph) {D i j k q r s x y:Nat} {f g:Nat→Nat}

/-- Ceiling of log₂(3m), including powers of two without rounding up. -/
def depth := (3*G.m-1).log2+1

theorem depth_bounds : 3*G.m≤2^G.depth ∧ 2^G.depth<6*G.m:=by
  have:=G.nonempty
  have:=Nat.lt_log2_self (n:=3*G.m-1)
  have:=Nat.log2_self_le (by omega:3*G.m-1≠0)
  unfold depth
  rw [Nat.pow_succ] at *
  omega

theorem depth_min (le:3*G.m≤2^D) : G.depth≤D:=by
  have:=G.nonempty
  exact (Nat.log2_lt (by omega:3*G.m-1≠0)).mpr (by omega)

def rows (D:Nat) := 2^D-2*G.m

theorem room (le:3*G.m≤2^D) : G.m≤G.rows D:=by unfold rows;omega

theorem positive : 0<G.cols:=by
  have:=G.ends 0 G.nonempty
  omega

def incident (r v:Nat) := r<G.m ∧ (v=G.first r ∨ v=G.second r)

def Covers (vs:List Nat) :=
  ∀i,i<G.m → G.first i∈vs ∨ G.second i∈vs

theorem simple (rows:Nat) : SimpleRows rows G.cols G.incident:=by
  rintro i j u v _ _ ne _ _ _ _ ⟨hi,iu⟩ ⟨hj,ju⟩ ⟨_,iv⟩ ⟨_,jv⟩
  have:=G.ends _ hi
  have:=G.ends _ hj
  by_cases h:u=v
  · exact h
  exact (ne (G.distinct i hi j hj (by omega) (by omega))).elim

def grid (D:Nat) : Grid:=Grid.explicit (G.rows D) G.cols G.incident (G.simple _)

/-- One list of column positions, in increasing row-index order. -/
def strip (D k:Nat) (f:Nat→Nat) :=
  (List.range k).map fun i=>(G.grid D).point i (f i)

/-- All column-zero cells, followed by the two endpoint lists. -/
def targets (D:Nat) : List Nat:=
  G.strip D (G.rows D) (fun _=>0) ++
    (G.strip D G.m G.first ++ G.strip D G.m G.second)

theorem strip_mem : x∈G.strip D k f ↔ ∃i,i<k ∧ x=(G.grid D).point i (f i):=by
  simp only [strip,List.mem_map,List.mem_range,eq_comm]

theorem strip_length : (G.strip D k f).length=k:=by simp [strip]

theorem length (le:3*G.m≤2^D) : (G.targets D).length=2^D:=by
  simp only [targets,List.length_append,strip_length,rows]
  omega

theorem full (le:3*G.m≤2^D) (x:Nat) : x∈G.targets D ↔ (G.grid D).valid x:=by
  have room:=G.room le
  simp only [targets,List.mem_append,strip_mem]
  constructor
  · rintro (⟨i,hi,eq⟩|⟨i,hi,eq⟩|⟨i,hi,eq⟩)
    · exact ⟨i,0,hi,G.positive,.inl rfl,eq⟩
    · have:=G.ends i hi
      exact ⟨i,G.first i,Nat.lt_of_lt_of_le hi room,(show G.first i<G.cols by omega),
        .inr ⟨hi,.inl rfl⟩,eq⟩
    exact ⟨i,G.second i,Nat.lt_of_lt_of_le hi room,(G.ends i hi).2.2,
      .inr ⟨hi,.inr rfl⟩,eq⟩
  rintro ⟨i,c,hi,_,allowed,eq⟩
  change c=0 ∨ G.incident i c at allowed
  rcases allowed with rfl|⟨h,rfl|rfl⟩
  · exact .inl ⟨i,hi,eq⟩
  · exact .inr (.inl ⟨i,h,eq⟩)
  exact .inr (.inr ⟨i,h,eq⟩)

theorem zero_mem (le:3*G.m≤2^D) : 0∈G.targets D:=by
  have:=G.nonempty
  have:=G.room le
  exact (G.full le _).mpr ⟨0,0,(by omega:0<G.rows D),G.positive,.inl rfl,
    (Grid.explicit_zero _ _ _ (G.simple (G.rows D))).symm⟩

def Allowed (D k:Nat) (f:Nat→Nat):=
  k≤G.rows D ∧ ∀i,i<k→f i<G.cols

theorem strip_clean (ok:G.Allowed D k f) : (G.strip D k f).Nodup:=by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j mi mj ne eq
  have a:=List.mem_range.mp mi
  have b:=List.mem_range.mp mj
  exact ne ((G.grid D).point_inj (Nat.lt_of_lt_of_le a ok.1)
    (Nat.lt_of_lt_of_le b ok.1) (ok.2 i a) (ok.2 j b) eq).1

theorem strip_split (a:G.Allowed D k f) (b:G.Allowed D q g)
    (sep:∀i,i<k→i<q→f i≠g i)
    (mx:x∈G.strip D k f) (my:y∈G.strip D q g) : x≠y:=by
  obtain ⟨i,hi,rfl⟩:=G.strip_mem.mp mx
  obtain ⟨j,hj,rfl⟩:=G.strip_mem.mp my
  intro eq
  obtain ⟨rfl,same⟩:=(G.grid D).point_inj (Nat.lt_of_lt_of_le hi a.1)
    (Nat.lt_of_lt_of_le hj b.1) (a.2 i hi) (b.2 j hj) eq
  exact sep _ hi hj same

theorem good (le:3*G.m≤2^D) : (G.grid D).frame.Good (G.targets D):=by
  have a:G.Allowed D (G.rows D) (fun _=>0):=⟨Nat.le_refl _,fun _ _=>G.positive⟩
  have b:G.Allowed D G.m G.first:=
    ⟨G.room le,fun i hi=>by have:=G.ends i hi;omega⟩
  have c:G.Allowed D G.m G.second:=⟨G.room le,fun i hi=>(G.ends i hi).2.2⟩
  refine ⟨List.nodup_append.mpr ⟨G.strip_clean a,List.nodup_append.mpr
    ⟨G.strip_clean b,G.strip_clean c,?_⟩,?_⟩,fun x m=>(G.full le x).mp m⟩
  · intro x mx y my
    exact G.strip_split b c (fun i h _=>Nat.ne_of_lt (G.ends i h).2.1) mx my
  intro x mx y my
  rcases List.mem_append.mp my with e|e
  · exact G.strip_split a b (fun i _ h=>Nat.ne_of_lt (G.ends i h).1) mx e
  exact G.strip_split a c (fun i _ h=>by have:=G.ends i h;omega) mx e

#print axioms depth_bounds
#print axioms full
#print axioms good
end SimpleGraph
end Single

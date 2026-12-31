import SkGridExplicit

namespace Single.Grid
variable {xs ys zs:List Nat} {a b x y u v t:Nat}

theorem mate (m:xs.map (·+a)=ys.map (·+b)) (hx:x∈xs) :
    ∃y∈ys,x+a=y+b:=by
  have e:x+a∈ys.map (·+b):=m ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,my,eq⟩:=List.mem_map.mp e
  exact ⟨y,my,eq.symm⟩

theorem different (nd:xs.Nodup) (len:2≤xs.length) :
    ∃x∈xs,∃u∈xs,x≠u:=by
  cases xs with
  | nil=>simp at len
  | cons x xs=>
    cases xs with
    | nil=>simp at len
    | cons u rest=>
      have ne:=List.nodup_cons.mp nd
      exact ⟨x,List.mem_cons_self,u,by simp,
        fun h=>ne.1 (List.mem_cons.mpr (.inl h))⟩

variable (G:Grid)

theorem via (hu:G.valid u) (row:G.row u=G.row x) (col:G.col u=v)
    (ne:v≠0) : G.hit x v:=by
  subst v
  exact G.shift_hit row (G.nonzero hu ne)

/-- A change of column sends the whole list in one fixed column to a
    second fixed column. If the first column is zero it gives a star. -/
theorem column_zero (gx:G.frame.Good xs) (gy:G.frame.Good ys)
    (m:xs.map (·+a)=ys.map (·+b))
    (hx:x∈xs) (hy:y∈ys) (xy:x+a=y+b)
    (rr:G.row x=G.row y) (zx:G.col x=0) (ny:G.col y≠0) :
    G.frame.Star xs:=by
  refine ⟨G.col y,?_⟩
  intro i hi
  obtain ⟨j,hj,ij⟩:=mate m hi
  have:=G.component (gx.2 _ hx) (gy.2 _ hy) (gx.2 _ hi) (gy.2 _ hj)
    (by omega:x+j=i+y)
  exact G.star_point (by omega) (G.via (gy.2 _ hj) (by omega) (by omega) ny)

/-- A nonzero column displacement must involve column zero, since the
    two distinct rows would otherwise have two common nonzero columns. -/
theorem columns (gx:G.frame.Good xs) (gy:G.frame.Good ys)
    (m:xs.map (·+a)=ys.map (·+b))
    (hx:x∈xs) (hy:y∈ys) (xy:x+a=y+b) (hu:u∈xs) (xu:x≠u)
    (rr:G.row x=G.row y) (cc:G.col x≠G.col y) :
    G.frame.Star xs ∨ G.frame.Star ys:=by
  by_cases zx:G.col x=0
  · exact .inl (G.column_zero gx gy m hx hy xy rr zx (by omega))
  by_cases zy:G.col y=0
  · exact .inr (G.column_zero gy gx m.symm hy hx xy.symm rr.symm zy zx)
  obtain ⟨v,hv,uv⟩:=mate m hu
  have hx':=gx.2 _ hx;have hy':=gy.2 _ hy
  have hu':=gx.2 _ hu;have hv':=gy.2 _ hv
  have polar:=G.component hx' hy' hu' hv' (by omega:x+v=u+y)
  have ne:G.row x≠G.row u:=fun f=>xu (G.same hx' hu' f (by omega))
  exact (cc (G.unique hx' hu' ne
    (G.nonzero hx' zx) (G.via hu' rfl (by omega) zx)
    (G.via hy' rr.symm rfl zy) (G.via hv' (by omega) (by omega) zy))).elim

/-- If a two-cell row uses columns 0 and v, every translate, even one
    intersecting the original list, uses the same two columns in a row. -/
theorem translated_duo (gx:G.frame.Good xs) (len:xs.length=2)
    (hx:x∈xs) (hu:u∈xs) (sx:G.col x=0) (su:G.col u≠0)
    (rows:∀i∈xs,∀j∈xs,G.row i=G.row j)
    (gz:G.frame.Good zs) (related:Related xs zs) :
    G.frame.Duo zs (G.col u):=by
  obtain ⟨a,b,m⟩:=related
  obtain ⟨z,hz,xz⟩:=mate m hx
  obtain ⟨t,ht,ut⟩:=mate m hu
  have eq:=G.component (gx.2 _ hx) (gx.2 _ hu) (gz.2 _ hz) (gz.2 _ ht)
    (by omega:x+t=z+u)
  have:=rows _ hx _ hu
  have link:G.hit z (G.col u):=G.via (gz.2 _ ht) (by omega) (by omega) su
  have length:=congrArg List.length m
  simp only [List.length_map] at length
  refine ⟨by omega,⟨z,hz,(G.star_point (by omega) link).1⟩,?_⟩
  intro w hw _
  obtain ⟨i,hi,wi⟩:=mate m.symm hw
  have:=G.component (gx.2 _ hx) (gx.2 _ hi) (gz.2 _ hz) (gz.2 _ hw)
    (by omega:x+w=z+i)
  have:=rows _ hx _ hi
  exact G.shift_hit (by omega:G.row z=G.row w) link

/-- A row displacement fixes all source and destination row indices.
    Their common columns form a subset of {0,v}. -/
theorem rows_case (gx:G.frame.Good xs) (gy:G.frame.Good ys) (len:2≤xs.length)
    (m:xs.map (·+a)=ys.map (·+b))
    (hx:x∈xs) (hy:y∈ys) (xy:x+a=y+b) (hu:u∈xs) (xu:x≠u)
    (rr:G.row x≠G.row y) :
    ∃v,∀zs:List Nat,G.frame.Good zs→Related xs zs→G.frame.Duo zs v:=by
  have hx':=gx.2 _ hx;have hy':=gy.2 _ hy
  obtain ⟨v,hv,uv⟩:=mate m hu
  have polar:=G.component hx' hy' (gx.2 _ hu) (gy.2 _ hv) (by omega:x+v=u+y)
  have cc:G.col x≠G.col u:=fun f=>xu (G.same hx' (gx.2 _ hu) (by omega) f)
  have sameCol:G.col x=G.col y:=by omega
  have uniform:∀i∈xs, G.row i=G.row x ∧
      (G.col i≠0 → G.hit x (G.col i) ∧ G.hit y (G.col i)):=by
    intro i hi
    obtain ⟨j,hj,ij⟩:=mate m hi
    have:=G.component hx' hy' (gx.2 _ hi) (gy.2 _ hj) (by omega:x+j=i+y)
    refine ⟨by omega,fun nz=>⟨G.via (gx.2 _ hi) (by omega) rfl nz,
      G.via (gy.2 _ hj) (by omega) (by omega) nz⟩⟩
  have rows:∀i∈xs,∀j∈xs,G.row i=G.row j:=
    fun i hi j hj=>(uniform i hi).1.trans (uniform j hj).1.symm
  have one:∀i∈xs,∀j∈xs,G.col i≠0→G.col j≠0→G.col i=G.col j:=by
    intro i hi j hj ni nj
    obtain ⟨ix,iy⟩:=(uniform i hi).2 ni
    obtain ⟨jx,jy⟩:=(uniform j hj).2 nj
    exact G.unique hx' hy' rr ix iy jx jy
  obtain ⟨i,hi,j,hj,zero,nonzero⟩ :
      ∃i∈xs,∃j∈xs,G.col i=0 ∧ G.col j≠0:=by
    by_cases zx:G.col x=0
    · exact ⟨x,hx,u,hu,zx,by omega⟩
    have zu:G.col u=0:=Classical.byContradiction (fun nu=>cc (one _ hx _ hu zx nu))
    exact ⟨u,hu,x,hx,zu,zx⟩
  have sub:xs⊆[i,j]:=by
    intro k hk
    by_cases zk:G.col k=0
    · exact List.mem_cons.mpr (.inl (G.same (gx.2 _ hk) (gx.2 _ hi) (rows _ hk _ hi)
        (zk.trans zero.symm)))
    have eq:=G.same (gx.2 _ hk) (gx.2 _ hj) (rows _ hk _ hj) (one _ hk _ hj zk nonzero)
    simp [eq]
  have upper:xs.length≤2:=gx.1.length_le_of_subset sub
  exact ⟨G.col j,fun _ good rel=>
    G.translated_duo gx (by omega) hi hj zero nonzero rows good rel⟩

/-- The required geometric separation follows from the two rulers, the
    radix separation and the exclusion of nonzero column rectangles. -/
theorem separates : G.frame.Separates:=by
  intro xs ys gx gy len _ apart rel
  obtain ⟨a,b,m⟩:=rel
  obtain ⟨x,hx,u,hu,ne⟩:=different gx.1 len
  obtain ⟨y,hy,xy⟩:=mate m hx
  have avoid:x≠y:=fun eq=>apart _ hx (eq.symm ▸ hy)
  by_cases rr:G.row x=G.row y
  · have nc:G.col x≠G.col y:=fun f=>avoid (G.same (gx.2 _ hx) (gy.2 _ hy) rr f)
    exact (G.columns gx gy m hx hy xy hu ne rr nc).elim Or.inl (fun s=>.inr (.inl s))
  exact .inr (.inr (G.rows_case gx gy len m hx hy xy hu ne rr))

theorem explicit_separates (rows cols:Nat) (edge:Nat→Nat→Prop)
    (simple:SimpleRows rows cols edge) :
    (explicit rows cols edge simple).frame.Separates:=(explicit rows cols edge simple).separates

#print axioms separates
#print axioms explicit_separates
end Single.Grid

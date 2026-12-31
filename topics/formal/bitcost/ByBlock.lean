import ByPathOne
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {A B:Int}

/-- A segment includes its own seed. When segments are assembled
    the copies of the seed in all but the lowest segment are dropped. -/
structure Piece (a k n w D:Nat) (A:Int) (l:Net) : Prop where
  legal:Legal l
  fit:Fits l w
  len:l.length=k+1
  seed:helper∈l
  covers:∀i:Nat,i<k→M (a+2*i)∈labels l
  left:∀c∈l,c.r=0
  charge:total (delta n) l=A
  levels:∃s:Int→Nat,s 1=0 ∧ s 3=1 ∧ Levels l s D

theorem Piece.solves (p:Piece a k n w D A l) : Solves l (targets a k):=by
  refine ⟨p.legal,?_⟩
  intro z m
  obtain ⟨i,hi,rfl⟩:=member m
  exact List.mem_cons_of_mem _ (p.covers i hi)

theorem Piece.staged (p:Piece a k n w D A l) : Staged l D:=by
  obtain ⟨s,zero,_,lv⟩:=p.levels
  exact ⟨s,zero,lv⟩

theorem Piece.labels (p:Piece a k n w D A l) (ha:6≤a) :
    (WordBits.labels l).Perm (3::targets a k):=by
  have nod:3∉targets a k:=by
    intro m
    obtain ⟨i,_,e⟩:=member m
    have:=M_eq3 e.symm;omega
  refine exact_cover (List.nodup_cons.mpr ⟨nod,nodup _ _⟩) ?_ ?_
  · intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_map.mpr ⟨helper,p.seed,rfl⟩
    obtain ⟨i,hi,rfl⟩:=member h
    exact p.covers i hi
  rw [WordBits.labels,List.length_map,p.len,List.length_cons,count];omega

theorem Piece.clean (p:Piece a k n w D A l) (v:Valid a k) (ha:6≤a) :
    (1::WordBits.labels l).Nodup:=by
  have nd:(1::3::targets a k).Nodup:=by
    rw [List.nodup_cons,List.mem_cons,List.nodup_cons]
    refine ⟨fun h=>h.elim (by decide) v.away,?_,nodup _ _⟩
    intro h
    obtain ⟨i,_,e⟩:=member h
    have:=M_eq3 e.symm;omega
  exact ((p.labels ha).symm.cons 1).nodup nd

theorem Piece.bounds (p:Piece a k n w D A l) (ha:6≤a) (m:x∈1::WordBits.labels l) :
    x=1 ∨ x=3 ∨ (a≤span x ∧ span x<a+2*k):=by
  rcases List.mem_cons.mp m with e|m
  · exact .inl e
  rcases List.mem_cons.mp ((p.labels ha).subset m) with e|m
  · exact .inr (.inl e)
  obtain ⟨i,hi,rfl⟩:=member m
  rw [span_M (by omega)];omega

theorem Levels.enlarge (lv:Levels l s D) (more:D≤h) : Levels l s h:=by
  intro c m
  exact ⟨(lv c m).1,Nat.le_trans (lv c m).2 more⟩

theorem desc_levels (ha:6≤a) (m:Nat) :
    Levels (descend a m) (levels (a+2*m)) (m+1):=by
  induction m generalizing a with
  | zero=>
    intro c h
    simp only [descend,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simp only [direct,levels_M _ (show 3≤a by omega)]
      simp [levels]
    simp [helper,levels]
  | succ m ih=>
    intro c h
    rw [descend] at h
    rcases List.mem_cons.mp h with rfl|h
    · have l:levels (a+2*(m+1)) 3=1:=by simp [levels]
      simp only [down,l,levels_M _ (show 3≤a by omega),levels_M _ (show 3≤a+2 by omega)]
      omega
    rw [show a+2*(m+1)=a+2+2*m by omega]
    exact ((ih (a:=a+2) (by omega)).enlarge (by omega)) _ h

theorem bank_levels (ha:6≤a) (m h:Nat) :
    Levels (bank a m h) (levels (a+2*m)) (1+max m h):=by
  induction h with
  | zero=>rw [bank];exact (desc_levels ha m).enlarge (by omega)
  | succ h ih=>
    intro c z
    rw [bank] at z
    rcases List.mem_cons.mp z with rfl|z
    · have l:levels (a+2*m) 3=1:=by simp [levels]
      simp only [extend,l,levels_M _ (show 3≤a+2*m+2*h by omega),
        levels_M _ (show 3≤a+2*m+2*h+2 by omega)]
      omega
    exact (ih.enlarge (by omega)) _ z

def block (a k:Nat) := bank a ((k-1)/2) (k/2)

theorem segment (ha:6≤a) (two:2≤n) (hk:1≤k) (fit:a+2*k≤w+2)
    (reach:k<2*D) :
    Piece a k n w D (↑(a+2*(k-1))) (block a k):=by
  have g:=build (m:=(k-1)/2) (h:=k/2) ha two (w:=w) (by omega)
  rw [show (k-1)/2+k/2+1=k by omega] at g
  refine ⟨g.legal,g.fit,g.len,g.seed,g.covers,g.left,by unfold block;rw [g.charge];omega,?_⟩
  refine ⟨levels (a+2*((k-1)/2)),by simp [levels],by simp [levels],?_⟩
  exact (bank_levels ha _ _).enlarge (by omega)

def trim (l:Net) : Net := l.reverse.tail.reverse

theorem last_seed (a k:Nat) :
    block a k=trim (block a k)++[helper]:=by
  have desc:∀m a:Nat,∃t:Net,descend a m=t++[helper]:=by
    intro m
    induction m with
    | zero=>intro a;exact ⟨[direct a],rfl⟩
    | succ m ih=>
      intro a
      obtain ⟨t,e⟩:=ih (a+2)
      exact ⟨down a::t,by rw [descend,e];rfl⟩
  have upper:∀h m:Nat,∃t:Net,bank a m h=t++[helper]:=by
    intro h
    induction h with
    | zero=>intro m;exact desc m a
    | succ h ih=>
      intro m
      obtain ⟨t,e⟩:=ih m
      exact ⟨extend (a+2*m+2*h)::t,by rw [bank,e];rfl⟩
  obtain ⟨t,e⟩:=upper (k/2) ((k-1)/2)
  unfold block
  rw [e]
  simp [trim]

#print axioms segment
#print axioms last_seed
end WordBits.Frontier

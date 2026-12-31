import FsOne

/- A single finite obstruction forces infinitely many exact minima.
   The obstruction here is placed at N=1, far below the onset. -/
namespace FiniteShift
open Breakpoint
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000

variable {W : List PolyZ} {N M : Nat} {T : List Int}

def readValue (N : Nat) (p : PolyZ) : Int :=
  if h:∃ a:Int,atN p N=(a:Rat) then Classical.choose h else 0

theorem Rows.decode (r : Rows N M T W) :
    W.map (readValue N)=T ∧
    ∀ p∈W,Height p M ∧ atN p N=(readValue N p:Rat) := by
  induction r with
  | nil => simp
  | @cons x p l W b e _ ih =>
    have ex : ∃ a:Int,atN p N=(a:Rat):=⟨x,e⟩
    have d:readValue N p=x:=by
      rw [readValue,dite_eq_left ex]
      exact Rat.intCast_inj.mp ((Classical.choose_spec ex).symm.trans e)
    refine ⟨by rw [List.map_cons,ih.1,d],?_⟩
    intro a t
    rcases List.mem_cons.mp t with rfl|t
    · exact ⟨b,by rw [d];exact e⟩
    exact ih.2 a t

theorem inj_list {α β : Type} {a : α→β} {s : List α} (h : (s.map a).Nodup) :
    ∀ p∈s,∀ r∈s,a p=a r → p=r := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨none,tail⟩:=List.nodup_cons.mp h
    intro p m q n e
    rcases List.mem_cons.mp m with rfl|pm
    · rcases List.mem_cons.mp n with rfl|n
      · rfl
      exact (none (List.mem_map.mpr ⟨q,n,e.symm⟩)).elim
    rcases List.mem_cons.mp n with rfl|n
    · exact (none (List.mem_map.mpr ⟨p,pm,e⟩)).elim
    exact ih tail _ pm _ n e

theorem Rows.valid (r : Rows N M T W) (p : 0<N) (nd : (1::T).Nodup)
    {l : List Int} (c : Gap.Circuit l) (out : Gap.Outputs T l) :
    Valid W N (readValue N) := by
  have eq:=r.decode.1
  obtain ⟨no,d⟩:=List.nodup_cons.mp nd
  rw [←eq] at d
  have both:∀ a∈W,1<readValue N a ∧ Gap.IsOdd (readValue N a):=by
    intro a h
    have mem : readValue N a ∈ T:=eq ▸ List.mem_map_of_mem h
    have u : readValue N a≠1:=fun e=>no (e ▸ mem)
    obtain ⟨pos,odd⟩:=c.good _ ((List.mem_cons.mp (out _ mem)).resolve_left u)
    exact ⟨by omega,odd⟩
  exact ⟨p,inj_list d,d,fun _ h=>(both _ h).1,fun _ h=>(both _ h).2,
    fun _ h=>(r.decode.2 _ h).2⟩

end
end FiniteShift

namespace FiniteShift.Seven
open Breakpoint Tiny ParitySeven Order122
set_option Elab.async false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
variable {N t L : Nat} {l : List Int}


def family := row target::bankRows

theorem valid (h : 1≤N) : Valid family N (readValue N) := by
  obtain ⟨nd,_,c,o,_⟩:=any_witness h
  exact (rows N).valid h nd c o

theorem value (N : Nat) : family.map (readValue N)=targets (2^N) := (rows N).decode.1

theorem height : ∀ p∈family, Height p 2:=fun _ m=>((rows 1).decode.2 _ m).1

theorem seed_high (s : Seed) : 4<extra family (readValue 1) := by
  apply Nat.lt_of_not_ge;intro small
  have c:=((valid (N:=1) (by decide)).demand _).mpr small
  rw [demand,value] at c
  exact (show ¬(12:Nat)≤11 by decide) ((at_one s 11).mp c)

theorem seed_exact (s : Seed) (h : 26880<N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k := by
  have late : onset 4 2<N:=by rw [show onset 4 2=26880 by decide];exact h
  let even:=26882
  have t : onset 4 2<even:=by unfold even;decide
  have p : 1≤even:=by unfold even;decide
  have cheap : extra family (readValue even)≤4:=by
    apply ((valid p).demand _).mp
    rw [demand,value]
    obtain ⟨_,l,c,o,e⟩:=any_witness p
    exact ⟨l,c,o,by rw [e];unfold even;decide⟩
  have a:=exact_alternation (valid p) (valid (N:=1) (by decide)) height (by decide)
    t cheap (seed_high s)
  have u:=valid (N:=N) (by omega)
  have z:=a.2.2.2 _ _ u late
  rw [← value,u.cost,u.minimum_eq,z,show family.length=7 by rfl,show even%2=0 by unfold even;decide]
  split <;> rfl

#print axioms seed_exact
end FiniteShift.Seven

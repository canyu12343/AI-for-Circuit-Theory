import SevenGraphOrder
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

def Answer (T:List Int) (n:Nat) (H:Int) :=
  ∃l,Circuit l ∧ Outputs T l ∧ l.length≤n ∧ ∀x∈l,x<H

def Saturated (A:List Int) (H:Int) (s:List Int) :=
  ∀x∈1::s,∀y∈1::s,∀z∈1::A,Small H z→Gate x y z→z∈1::s

theorem grow (A:List Int) (H:Int) (n:Nat)
    (c:Circuit l) (clean:Clean l) (sub:l⊆A) (low:∀x∈l,x<H)
    (credit:A.length≤n+l.length) :
    ∃s,Circuit s ∧ s.length≤A.length ∧ (∀x∈s,x<H) ∧ Saturated A H s := by
  induction n generalizing l with
  | zero =>
    have all (x:Int) (m:x∈1::A) : x∈1::l := by
      rcases List.mem_cons.mp m with rfl|hx
      · exact List.mem_cons_self
      by_cases hit:x∈l
      · exact List.mem_cons_of_mem _ hit
      have nd : (x::l).Nodup := List.nodup_cons.mpr ⟨hit,clean.1⟩
      have len:=nd.length_le_of_subset (List.cons_subset.mpr ⟨hx,sub⟩)
      rw [List.length_cons] at len
      omega
    exact ⟨l,c,clean.1.length_le_of_subset sub,low,fun _ _ _ _ _ m _ _=>all _ m⟩
  | succ n ih =>
    by_cases can:∃x∈1::l,∃y∈1::l,∃z∈1::A,Small H z ∧ Gate x y z ∧ z∉1::l
    · obtain ⟨x,mx,y,my,z,mz,sz,g,fresh⟩:=can
      have k : z≠1 ∧ z∉l := by simpa using fresh
      have nd:Clean (z::l) := ⟨List.nodup_cons.mpr ⟨k.2,clean.1⟩,
        fun h=>(List.mem_cons.mp h).elim (Ne.symm k.1) clean.2⟩
      exact ih (.push c mx my g sz.1 sz.2.2) nd
        (List.cons_subset.mpr ⟨(List.mem_cons.mp mz).resolve_left k.1,sub⟩)
        (List.forall_mem_cons.mpr ⟨sz.2.1,low⟩) (by rw [List.length_cons];omega)
    refine ⟨l,c,clean.1.length_le_of_subset sub,low,?_⟩
    intro x mx y my z mz sz g
    exact Classical.byContradiction (fun h=>can ⟨_,mx,_,my,_,mz,sz,g,h⟩)

theorem saturate (A:List Int) (H:Int) :
    ∃s,Circuit s ∧ s.length≤A.length ∧ (∀x∈s,x<H) ∧ Saturated A H s :=
  grow A H A.length .root (by simp [Clean]) (by simp) (by simp) (by simp)

theorem pack (target:∀x∈1::T, Small H x) (su:Small H u) (sv:Small H v)
    (reach:∀known:Int→Prop, known 1→Closed (1::T) u v known→∀x∈1::T,known x) :
    Answer T (T.length+2) H := by
  obtain ⟨s,c,len,low,full⟩:=saturate (u::v::T) H
  have ok : Closed (1::T) u v (fun x=>x∈1::s) := by
    intro x y z hx hy mem g
    rcases mem with m|e|e
    · exact full _ hx _ hy _ (through _ (through _ m)) (target _ m) g
    · subst z;exact full _ hx _ hy _ (by simp) su g
    subst z;exact full _ hx _ hy _ (by simp) sv g
  have out := reach _ List.mem_cons_self ok
  exact ⟨s,c,fun x m=>out x (List.mem_cons_of_mem _ m),by simpa using len,low⟩

theorem none_needed (o:Top (1::l) r H) (out:Outputs T l) (target:∀x∈T,x≠H)
    (none:∀x,¬Must (1::l) r H x) : Answer T l.length H := by
  obtain ⟨s,c,len,low,full⟩:=saturate l H
  have all : ∀x∈1::l, x≠H→x∈1::s := by
    refine by_time (r:=r) (P:=fun x=>x≠H→x∈1::s) ?_
    intro z mz ih nz
    by_cases eq:z=1
    · rw [eq];exact List.mem_cons_self
    obtain ⟨a,ma,b,mb,pa,pb,g,na,nb⟩:=alternative mz eq (none z)
    exact full _ (ih a ma pa na) _ (ih b mb pb nb) z mz (o.low _ mz nz) g
  exact ⟨s,c,fun x mx=>all _ (out x mx) (target x mx),len,low⟩

#print axioms pack
#print axioms none_needed
end Safe.Seven.Graph

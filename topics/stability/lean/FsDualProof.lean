import FsDualPush

/- If the newest coefficient is used fewer than twice at the leaves,
   remove its instruction and add one terminal occurrence. This ends at
   a repeated newest coefficient, giving the finite Scan below. -/
namespace FiniteShift.Transpose
open Order122
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {C D E : Labels} {z t : Value} {n : Nat} {Z : Terms}

theorem supplied_fill (h : Supplied E C Z) : Fill E C Z.length (eval Z) := by
  induction Z with
  | nil => rw [List.length_nil,Fill];rfl
  | cons a Z ih =>
    obtain ⟨m,e⟩:=h _ List.mem_cons_self
    obtain ⟨i,g⟩:=List.mem_iff_get.mp m
    rw [List.length_cons,Fill]
    exact ⟨i,_,_,e,by rw [g];rfl,ih (fun x hx=>h _ (List.mem_cons_of_mem _ hx))⟩

theorem extract (h : Supplied E (z::C) Z) :
    Supplied E C Z ∨ ∃ x W, Atom E x ∧ Supplied E (z::C) W ∧
        Z.length=W.length+1 ∧ eval Z=add (mul z x) (eval W) := by
  induction Z with
  | nil => exact .inl (by simp [Supplied])
  | cons a Z ih =>
    obtain ⟨m,t⟩:=h _ List.mem_cons_self
    have f : Supplied E (z::C) Z:=fun x u=>h _ (List.mem_cons_of_mem _ u)
    rcases List.mem_cons.mp m with e|e
    · exact .inr ⟨a.2,Z,t,f,rfl,by rw [eval,e]⟩
    rcases ih f with k|⟨x,W,p,s,l,g⟩
    · left
      intro y b
      rcases List.mem_cons.mp b with rfl|b
      · exact ⟨e,t⟩
      exact k _ b
    refine .inr ⟨x,a::W,p,?_,by simp [l],?_⟩
    · intro y b
      rcases List.mem_cons.mp b with rfl|b
      · exact ⟨List.mem_cons_of_mem _ e,t⟩
      exact s _ b
    rw [eval,g,eval,add_swap]

theorem split_terms (h : Supplied E (z::C) Z) (l : 2≤Z.length) :
    End E (z::C) (Z.length-2) (eval Z) ∨ Supplied E C Z ∨
    ∃ x W, Atom E x ∧ Supplied E C W ∧ Z.length=W.length+1 ∧
      eval Z=add (mul z x) (eval W) := by
  rcases extract h with a|⟨x,W,ax,k,u,e⟩
  · exact .inr (.inl a)
  rcases extract k with b|⟨y,V,ay,v,m,f⟩
  · exact .inr (.inr ⟨_,_,ax,b,u,e⟩)
  left
  rw [show Z.length-2=V.length by omega]
  exact ⟨x,y,eval V,ax,ay,supplied_fill v,by rw [e,f];rfl⟩

theorem empty_length (h : Supplied E [] Z) : Z.length=0 := by
  cases Z with
  | nil => rfl
  | cons a Z => exact (List.not_mem_nil (h a List.mem_cons_self).1).elim

theorem finished (b : Built C) (h : End E C (Z.length-2) (eval Z)) (l : 2≤Z.length) :
    Scan E (eval Z) (C.length+Z.length-3) [1] := by
  rw [show C.length+Z.length-3=C.length+(Z.length-2)-1 by omega]
  exact rewind b (Scan.finish h)

theorem compact (zero : 0∈E) (b : Built C) (h : Supplied E C Z) (l : 2≤Z.length) :
    Scan E (eval Z) (C.length+Z.length-3) [1] := by
  induction b generalizing Z with
  | start =>
    rcases split_terms h l with f|m|⟨x,W,_,s,u,_⟩
    · exact finished .start f l
    · have:=empty_length m;omega
    have:=empty_length s;omega
  | @push C z prior next ih =>
    rcases split_terms h l with f|m|⟨x,W,a,s,u,e⟩
    · exact finished (.push prior next) f l
    · obtain ⟨i,j,_,k,eq⟩:=next
      let V:Terms := (C.get i,0)::Z
      have v : Supplied E C V := by
        intro y t
        rcases List.mem_cons.mp t with rfl|w
        · exact ⟨List.get_mem _ i,Atom.base zero⟩
        exact m _ w
      have g : eval V=eval Z := by simp [V,eval]
      have q:=ih v (by simp [V];omega)
      rw [g,show C.length+V.length-3=(z::C).length+Z.length-3 by simp [V];omega] at q
      exact q
    obtain ⟨i,j,_,k,eq⟩:=next
    let V:Terms := (C.get i,x)::(C.get j,rot k x)::W
    have v : Supplied E C V := by
      intro y t
      rcases List.mem_cons.mp t with rfl|w
      · exact ⟨List.get_mem _ i,a⟩
      rcases List.mem_cons.mp w with rfl|d
      · exact ⟨List.get_mem _ j,a.rotate k⟩
      exact s _ d
    have g : eval V=eval Z := by
      change add (mul (C.get i) x) (add (mul (C.get j) (rot k x)) (eval W))=eval Z
      rw [e,eq,mul_comm (add _ _) x,mul_add,mul_comm x (C.get i),←rot_mul k x,
        mul_comm (rot k x),add_assoc]
    have q:=ih v (by simp [V])
    rw [g,show C.length+V.length-3=(z::C).length+Z.length-3 by simp [V];omega] at q
    exact q

/-- A live n+1 gate computation gives a finite coefficient search with
    at most n instructions. Neither topology nor shift bounds are inputs. -/
theorem direct (zero : 0∈E) (hit : Back E (n+1) [t]) : Scan E t n [1] := by
  let P:Terms := [(t,1)]
  have tag : Tagged [1] P := by
    intro a h
    rw [List.mem_singleton] at h
    subst a
    exact Atom.base List.mem_cons_self
  obtain ⟨C,Z,b,u,l,w,e⟩:=transpose (n:=n+1) (E:=E) .start tag hit (.inr (by omega))
  have s:=compact zero b u l
  have j:C.length+Z.length-3=n := by simp [P] at w;omega
  have f:eval Z=t := by simpa [P,eval] using e
  rw [f,j] at s
  exact s

#print axioms direct
end FiniteShift.Transpose

namespace FiniteShift.Quartic
open Transpose

theorem dual_exact
    (even : ¬Scan [0,1,8203,8207,8191] 9001151604744555 3 [1])
    (odd : ¬Scan [0,1,4107,4111,4095] 562193955041643 4 [1])
    {N : Nat} (h : cutoff N<N) (n : Nat) :
    FreeCut.Cost (targets (2^N)) n ↔ (if N%2=0 then 8 else 9)≤n := by
  exact exact_from_trimmed (fun b=>even (direct List.mem_cons_self b))
    (fun b=>odd (direct List.mem_cons_self b)) h n

#print axioms dual_exact
end FiniteShift.Quartic

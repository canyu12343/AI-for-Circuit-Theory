import GcPeel
import FgSupport
namespace Fixed.Tri
open Low Ratios
open Single (dot ss)
variable {w l r : Digits} {t : List Nat} {a : Dig} {e n : Nat}

theorem oneNonzero (a : Dig) : ss [a]≠0 := by
  rcases a with ⟨b,g⟩
  have := Int.pow_pos (m:=g) (by decide : (0:Int)<2)
  cases b <;> simp [ss,dot] <;> omega

theorem tiny (h : w.length≤2) (m : a∈w) (s : ss w=0) :
    w.map Prod.snd=[a.2,a.2] := by
  rcases w with _ | ⟨b,_|⟨q,_|r⟩⟩
  · contradiction
  · exact (oneNonzero b s).elim
  · obtain ⟨i,t⟩ := b
    obtain ⟨j,d⟩ := q
    have u := Int.pow_pos (m:=t) (by decide : (0:Int)<2)
    have v := Int.pow_pos (m:=d) (by decide : (0:Int)<2)
    have eq : (2:Int)^t=2^d := by
      cases i <;> cases j <;> simp [ss,dot] at s <;> omega
    have g : t=d := by
      rcases Nat.lt_trichotomy t d with z|z|z
      · have := Int.pow_lt_pow_of_lt (by decide : (1:Int)<2) z;omega
      · exact z
      have := Int.pow_lt_pow_of_lt (by decide : (1:Int)<2) z;omega
    subst d
    simp at m
    rcases m with rfl|rfl <;> rfl
  simp at h

theorem spare (sz : w.length=8) (len : t.length=6) (far : Far t)
    (s : ss w=binary t) (m : e∈w.map Prod.snd)
    (outside : ∀ i∈t,e+70<i ∨ i+70<e) :
    (w.map Prod.snd).Perm (e::e::t) := by
  let rhs:=t.map (fun i => (false,i))
  have q0 : ss (w++rhs)=0 := by
    rw [sum_append,s]
    have f : ss rhs= -binary t := by
      have z:=sum_shift ⟨false,0⟩ (colored t)
      rw [colored_sum] at z
      simpa [Shift.weight,colored,shiftBy,Function.comp_def,rhs] using z
    rw [f];omega
  have nr : rhs.length=6 := by simp [rhs,len]
  obtain ⟨p,r,g,u⟩ := closeTo (w:=w++rhs) (by simp [sz,nr]) q0 e
  have drop : rhs.filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a h f
    obtain ⟨i,mi,rfl⟩:=List.mem_map.mp h
    have l := g _ f
    rw [List.length_append,sz,nr] at l
    have b := outside _ mi
    dsimp at l;omega
  rw [List.filter_append,drop,List.append_nil] at u
  have perm := List.filter_append_perm p w
  have sc:=Single.Digits.ss_perm perm
  rw [sum_append,u,Int.zero_add,s] at sc
  have min := Single.weight_two far sc
  have l := perm.length_eq
  rw [List.length_append,sz] at l
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  have two := tiny (w:=w.filter p) (by omega)
    (List.mem_filter.mpr ⟨h,r _ rfl⟩) u
  have high := (Single.rigid_two far sc (by
    have ne : (w.filter p).length=2 := by
      have := congrArg List.length two
      simpa using this
    omega)).map Prod.snd
  have q : ((w.filter (fun d=> !p d)).map Prod.snd).Perm t := by
    simpa [Function.comp_def] using high
  have rem := perm.map Prod.snd
  rw [List.map_append,two] at rem
  exact rem.symm.trans ((q.cons _).cons _)
end Fixed.Tri

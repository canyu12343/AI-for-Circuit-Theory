import FsInteger

/- A concrete one-point exclusion. The necessary finite hypothesis
   involves no symbolic exponents or polynomial evaluation. -/
namespace FiniteShift.Seven
open Breakpoint Tiny ParitySeven Order122
set_option Elab.async false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
variable {N t L : Nat} {l : List Int}

def Seed : Prop :=
  ¬Back [0,1,4117,21,17,536887301,536887297,32769] 5 [285973025227178009]

theorem one_upper : Gap.Circuit (six 2) := by
  let x:Int:=2
  have hx:x=(2:Int)^1:=rfl
  have k:1≤(1:Nat):=Nat.le_refl _
  change Gap.Circuit (six x)
  unfold six
  refine add (a:=C x) (b:=V1 x) ?_ (by simp [bank]) (by simp) k hx (show 1≤14 by decide) (sixEq x)
  refine ParitySeven.step (a:=C x) (b:=S x) ?_ (by simp [bank]) (by simp) k hx (show 1≤29 by decide)
    (.inl (by unfold V1;omega)) (by unfold x;decide)
  refine add (a:=D x) (b:=R x) ?_ (by simp [bank]) (by simp) k hx (show 1≤39 by decide)
    (by unfold S;omega)
  refine add (a:=D x) (b:=Q x) ?_ (by simp [bank]) (by simp) k hx (show 1≤31 by decide)
    (by unfold R;omega)
  refine add (a:=P x) (b:=P x) ?_ (by simp) (by simp) k hx (show 1≤2 by decide)
    (by unfold Q;omega)
  exact ParitySeven.step (a:=D x) (b:=C x) (bankOK k hx) (by simp [bank]) (by simp [bank]) k hx
    (show 1≤27 by decide) (.inl (by unfold P;omega)) (by unfold x;decide)


theorem any_witness (h : 1≤N) :
    (1::targets (2^N)).Nodup ∧
    ∃ l, Gap.Circuit l ∧ Gap.Outputs (targets (2^N)) l ∧ l.length=6+Limit N := by
  by_cases d:2≤N
  · exact ⟨(witness d).1,(witness d).2.2⟩
  have e:N=1:=by omega
  subst N
  refine ⟨by decide,_,one_upper,?_,rfl⟩
  intro z m
  change z∈1::six (2^1)
  simp only [targets,six,List.mem_cons] at *
  grind

theorem one_no_shorter (seed : Seed) : NoShorter 1 := by
  intro l r out
  change 6≤l.length
  apply Nat.le_of_not_gt;intro small
  apply seed
  have a : imageInt (T (2^1))=285973025227178009:=by decide
  rw [←a]
  apply integer_back r out (by omega)
  have e : (1::bank (2^1)).map imageInt=[1,4117,21,17,536887301,536887297,32769]:=by decide
  rw [e]
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem any_exact (h : 1≤N) (s : NoShorter N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k := by
  obtain ⟨nd,l,c,o,n⟩:=any_witness h
  have u:6+Limit N=(if N%2=0 then 11 else 12) := by
    unfold Limit;split <;> rfl
  rw [←u]
  constructor
  · rintro ⟨j,p,q,m⟩
    obtain ⟨no,d⟩:=List.nodup_cons.mp nd
    obtain ⟨g,b⟩:=List.nodup_cons.mp d
    have z:(1::bank (2^N)).Nodup :=
      List.nodup_cons.mpr ⟨fun a=>no (List.mem_cons_of_mem _ a),b⟩
    have sep:∀ x∈[T (2^N)], x∉1::bank (2^N) := by
      intro x a w
      obtain rfl:=List.mem_singleton.mp a
      rcases List.mem_cons.mp w with e|e
      · exact no (List.mem_cons.mpr (.inl e.symm))
      exact g e
    obtain ⟨r,v,a⟩:=FreeCut.cut (T:=[T (2^N)]) p q z sep
    have i:=s _ r (v List.mem_cons_self)
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add (Nat.le_refl 6) i) a) m
  exact fun v=>⟨_,c,o,by omega⟩

theorem at_one (seed : Seed) (k : Nat) :
    FreeCut.Cost (targets 2) k ↔ 12≤k :=
  any_exact (N:=1) (by decide) (one_no_shorter seed) k

#print axioms any_witness
#print axioms at_one
end FiniteShift.Seven

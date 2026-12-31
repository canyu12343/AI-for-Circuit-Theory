import FaAction
import FaTest

namespace Fixed

/-- A guarded list of addresses, before normalization to its odd part. -/
structure GuardBlock (S : Addresses) (P : List Int) : Prop where
  len : P.length = 32
  clean : P.Nodup
  nonneg : ∀ i ∈ P, 0 ≤ i
  inside : S.accepts P

/-- The shorter summand consists of up to two words disjoint from P. -/
structure Offered (S : Addresses) (P : List Int) (ws : List Word) : Prop where
  valid : ∀ w ∈ ws, S.accepts w.addr
  different : ∀ w ∈ ws, ∀ i ∈ P, i ∉ w.addr
  few : ws.length ≤ 2
  tiny : ∀ w ∈ ws, w.addr.length ≤ 8

variable {S : Addresses} {P : List Int} {ws : List Word}

theorem Offered.shift (o : Offered S P ws) (b : Bool) (j : Int) :
    Offered S P (ws.map (shiftWord b j)) := by
  constructor
  · intro w m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact o.valid t mt
  · intro w m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact o.different t mt
  · rw [List.length_map]
    exact o.few
  intro w m
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  exact o.tiny t mt

theorem GuardBlock.scaled (G : GuardBlock S P)
    {f m d e : Nat} {p : Int} (sign : Bool) (repr : weight P=2^f*p)
    (count : d+f=m+e) :
    let t := (Word.mk ⟨sign,d⟩ P).terms;
    Proper 0 t ∧ score 0 t = 2^m*times sign e p := by
  have pos : 0 ≤ (Term.mk sign d).exp+0 := by simp
  refine ⟨word_proper pos G.nonneg,?_⟩
  rw [word_mul pos G.nonneg,repr,← times_collect sign count]
  cases sign <;> simp [Term.eval,times,Int.neg_mul]

/-- A numeric probe identity after clearing denominators. Distinct denominators
    are permitted for both signed-sum representations. -/
theorem guard_integer
    (G : GuardBlock S P) (o : Offered S P ws)
    {p c V : Int} {fp fc fv : Nat} {kc kv : Int} {r : List Term}
    (pval : weight P = 2^fp*p)
    (cfit : Proper kc (ws.flatMap Word.terms))
    (cval : score kc (ws.flatMap Word.terms) = 2^fc*c)
    (odd : ¬ (2:Int) ∣ c)
    (vfit : Proper kv r) (vval : score kv r = 2^fv*V) (cap : r.length ≤ 26)
    {u v s t : Nat} {α β : Bool}
    (probe : times true u p + times true s c = times α v p + times β t V) :
    α=true ∧ u=v ∧ ∃ d : Nat, V=times β d c := by
  let M := fp+fc+fv
  let a := Term.mk true (fc+fv+u : Nat)
  let b := Term.mk (!α) (fc+fv+v : Nat)
  let j := kc + (↑(fp+fv+s) : Int)
  let i := kv + (↑(fp+fc+t) : Int)
  let W := ws.map (shiftWord true j)
  let R := r.map (shiftTerm (!β) i)
  have A := G.scaled (m:=M) (d:=fc+fv+u) (e:=u) true pval (by unfold M;omega)
  have B := G.scaled (m:=M) (d:=fc+fv+v) (e:=v) (!α) pval (by unfold M;omega)
  have C : Proper 0 (W.flatMap Word.terms) ∧
      score 0 (W.flatMap Word.terms) = 2^M*times true s c := by
    unfold W
    rw [words_shift]
    exact shift_scaled (d:=fp+fv+s) true cfit cval
      (by unfold j;omega) (by unfold M;omega)
  have U : Proper 0 R ∧ score 0 R = 2^M*times (!β) t V :=
    shift_scaled (d:=fp+fc+t) (!β) vfit vval
      (by unfold i;omega) (by unfold M;omega)
  have fit : Proper 0 (twoWords P a b (W.flatMap Word.terms ++ R)) :=
    proper_append.mpr ⟨A.1,proper_append.mpr ⟨B.1,proper_append.mpr ⟨C.1,U.1⟩⟩⟩
  have z : score 0 (twoWords P a b (W.flatMap Word.terms ++ R))=0 := by
    simp only [twoWords,score_append]
    rw [A.2,B.2,C.2,U.2,times_neg,times_neg,Int.mul_neg,Int.mul_neg]
    have orig := congrArg (fun x : Int => (2:Int)^M*x) probe
    rw [Int.mul_add,Int.mul_add] at orig
    omega
  have w := o.shift true j
  have main := guard S G.len G.clean G.inside w.valid w.different w.few w.tiny
    (by simpa [R] using cap : R.length ≤ 26) fit z
  have e : u=v := by
    have h := main.1
    simp [a,b] at h
    omega
  have pol : α=true := by
    have h := main.2.1
    cases α <;> simp [a,b] at h ⊢
  subst α
  subst v
  exact ⟨rfl,rfl,odd_signed odd (show times true s c=times β t V by omega)⟩

/-- Keep every full address list, with the same translation of all word
    coefficients. This produces the inspected slot's integer representation. -/
theorem transport_words
    {c V : Int} {fc d : Nat} {kc : Int} {β : Bool}
    (fit : Proper kc (ws.flatMap Word.terms))
    (val : score kc (ws.flatMap Word.terms)=2^fc*c)
    (eq : V=times β d c) :
    let j : Int := kc+d-fc;
    let out := ws.map (shiftWord β j);
    Proper fc (out.flatMap Word.terms) ∧ score fc (out.flatMap Word.terms)=2^fc*V := by
  dsimp only
  rw [words_shift,eq]
  exact shift_scaled (d:=d) β fit val (by omega) (by omega)

#print axioms guard_integer
#print axioms transport_words
end Fixed

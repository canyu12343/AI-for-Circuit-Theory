import FsTrim
import FsCompact
import QfDichotomy

/- An unbounded integer program maps directly to a finite ring program.
   This part has no large-parameter hypothesis, nor any primality premise. -/
namespace FiniteShift.Order122
open Breakpoint RootThree
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 1800000

variable {a b z : Int} {B l : List Int} {n : Nat} {E : List Value}

def imageInt (a : Int) : Value := rem modulus a

theorem step_image (h : Gap.Gate a b z) :
    ∃ i j:Fin 122, step i j (imageInt a) (imageInt b)=imageInt z := by
  obtain ⟨s,u,v,e⟩:=step_shift h
  obtain ⟨i,x⟩:=edge (u.signed s) 0
  obtain ⟨j,y⟩:=edge (v.signed s) 0
  rw [show tw 0=1 by rfl,Rat.mul_one] at x y
  have r:=((x.mul (Residue.cast a).reduce).add (y.mul (Residue.cast b).reduce)).reduce
  rw [e] at r
  exact ⟨_,_,Residue.unique_val r (Residue.cast z).reduce⟩

theorem run_image (r : FreeCut.Run B l) :
    Run ((1::B).map imageInt) (l.map imageInt) := by
  induction r with
  | start => exact .start
  | @step a b z l _ x y h _ _ ih =>
    obtain ⟨i,j,v⟩:=step_image h
    change Run _ (imageInt z::l.map imageInt)
    rw [←v]
    apply Run.push ih
    · exact List.mem_append.mpr (x.symm.imp (List.mem_map_of_mem) (List.mem_map_of_mem))
    exact List.mem_append.mpr (y.symm.imp (List.mem_map_of_mem) (List.mem_map_of_mem))

theorem integer_back (r : FreeCut.Run B l) (out : z∈l) (len : l.length≤n)
    (env : (1::B).map imageInt ⊆ E) : Back E n [imageInt z] := by
  exact trim (run_image r) env (by simp)
    (by intro y h;obtain rfl:=List.mem_singleton.mp h;exact List.mem_append_left _ (List.mem_map_of_mem out))
    (by simpa using len)

end FiniteShift.Order122

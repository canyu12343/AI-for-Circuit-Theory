import FgRecords

namespace FanIn.Sample
noncomputable section

abbrev Pin := Option (Nat × Nat)

def pinned : Pin → Pick → Prop
  | none, _ => True
  | some (u,i),x => u=x.shift ∧ i=x.index

def event : List Pin → List Pick → Prop
  | [], _ => True
  | _::_, [] => False
  | p::ps, x::xs => pinned p x ∧ event ps xs

variable {g d W a b : Nat}

def weight : List (Stage g d W a b) → List Pin → Int
  | _, [] => 1
  | [], _::_ => 0
  | _::ss, none::ps => weight ss ps
  | s::ss, some _::ps => ((W:Int)*s.D)*weight ss ps

def legal : List (Stage g d W a b) → List Pin → Prop
  | _, [] => True
  | [], _::_ => False
  | _::ss, none::ps => legal ss ps
  | s::ss, some (u,i)::ps => u<W ∧ i<s.D ∧ legal ss ps

theorem pinned_one (s : Stage g d W a b) {u i : Nat} (hu : u<W) (hi : i<s.D) :
    number s.options (pinned (some (u,i))) = 1 := by
  unfold number Stage.options raw windows
  simp only [tot_flat, tot_map, pinned, flag_joint, tot_lmul, hit_sum, flag_true hi,
    Int.mul_one, flag_true hu]

theorem event_step (s : Stage g d W a b) (ss : List (Stage g d W a b)) (p : Pin) (ps : List Pin) :
    number (allRecords (s::ss)) (event (p::ps)) =
      number s.options (pinned p) * number (allRecords ss) (event ps) := by
  unfold number
  rw [allRecords]
  simp only [tot_flat, tot_map, event, flag_joint, tot_lmul, tot_rmul]

theorem all_next (s : Stage g d W a b) (ss : List (Stage g d W a b)) :
    ((allRecords (s::ss)).length : Int) =
      ((W:Int)*s.D) * (allRecords ss).length := by
  simp only [all_length,List.map_cons,List.prod_cons,Int.natCast_mul]

theorem pin_free (s : Stage g d W a b) :
    number s.options (pinned none) = (W:Int)*s.D := by
  have hh := congrArg List.length (raw_eq W s.D (shifted g s.coeff s.A))
  rw [List.length_map,choices_length] at hh
  simp [number,pinned,Stage.options,hh]

/-- The law of any partial assignment on all records, including the empty event. -/
theorem event_mass {ss : List (Stage g d W a b)} {ps : List Pin} (h : legal ss ps) :
    weight ss ps * number (allRecords ss) (event ps) = (allRecords ss).length := by
  induction ps generalizing ss with
  | nil =>
    simp only [weight,number,event,flag_true True.intro,tot_const,Int.mul_one,Int.one_mul]
  | cons p ps ih =>
    cases ss with
    | nil => simp [legal] at h
    | cons s ss =>
      rw [all_next, event_step]
      cases p with
      | none =>
        rw [pin_free,weight, Int.mul_left_comm, ih h]
      | some r =>
        obtain ⟨u,i⟩ := r
        obtain ⟨hu,hi,ht⟩ := h
        rw [pinned_one s hu hi, weight, Int.one_mul, Int.mul_assoc, ih ht]

theorem weight_pos {ss : List (Stage g d W a b)} {ps : List Pin} (h : legal ss ps)
    (hw : 0<W) : 0 < weight ss ps := by
  induction ps generalizing ss with
  | nil => simp [weight]
  | cons p ps ih =>
    cases ss with
    | nil => simp [legal] at h
    | cons s ss =>
      cases p with
      | none => exact ih h
      | some r =>
        obtain ⟨u,i⟩ := r
        exact Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hw)
          (Int.natCast_pos.mpr s.nonempty)) (ih h.2.2)

end
end FanIn.Sample

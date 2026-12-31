import FsSpan
import FsReplay
import FsWindow

/-!
A concrete ternary program. Requests use three distinct moduli, two
zero residues, and one unnormalized residue. The third request is
chosen after the lower layer. The ensuing arithmetic
is performed on actual positive labels. No search is used.
-/
namespace FanIn.Star.Example
open FanIn.Mixed

private def first : List Request := [⟨2,0⟩,⟨5,8⟩]
private def extra : List Request := [⟨4,0⟩]
private def single (p x : Nat) : Group := ⟨⟨p,x⟩,[],0⟩
private def bottom : Block := ⟨2,[single 0 4,single 1 4],[38]⟩
private def low : Layer := ⟨54175,1,1,0,[bottom]⟩
private def top : Block := ⟨2,[single 0 54136,single 1 4],[344]⟩
private def high : Layer := ⟨4265360604,0,7,0,[top]⟩

private theorem good : Valid (first++extra) := by
  simp [Valid,first,extra]

private theorem first_has (x : Nat) (h : x=4 ∨ x=38) : Stock (palette 3 first) 0 x := by
  have mem : x∈entries 3 1 first := by change x∈[4,38]; simp [h]
  exact .inr ⟨item 3 x,List.mem_map.mpr ⟨_,mem,rfl⟩,rfl,Nat.zero_le _⟩

private theorem all_has (x : Nat) (h : x=4 ∨ x=344) :
    Stock (palette 3 (first++extra)) 0 x := by
  have mem : x∈entries 3 1 (first++extra) := by change x∈[4,38,344]; simp;omega
  exact .inr ⟨item 3 x,List.mem_map.mpr ⟨_,mem,rfl⟩,rfl,Nat.zero_le _⟩

private theorem grid : Packed 1 1 bottom.S 0 bottom.gs := by
  simp [bottom,single,Packed,Grid,Window,Group.slots,Group.width]

private theorem lower_layout : Layout 3 (palette 3 first) [] 0 1 1 1 bottom := by
  refine ⟨grid,by decide,?_,?_,?_,?_,?_,?_⟩
  · simp [bottom,single]
  · simp [bottom,single]
  · simp [bottom,single]
  · intro c hc
    simp only [bottom,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> exact .inl (first_has 4 (.inl rfl))
  · simp [bottom,single]
  · intro y hy
    have eq : y=38 := by simpa [bottom] using hy
    exact .inl (first_has y (.inr eq))

private theorem lower_step : Next 3 (palette 3 first) 500 [] low := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · exact ⟨by decide,by trivial⟩
  intro b hb
  simp [low] at hb
  subst b
  exact ⟨1,1,1,lower_layout⟩

private theorem previous : Label 3 low 0 54136 := by
  have slot : Label 3 low 0
      (emitted 3 bottom.S (target 3 (low.initial 3) []) (single 0 4) [single 1 4]) :=
    .short (before:=[]) (b:=bottom) (after:=[]) (pre:=[])
      rfl (by decide) grid rfl rfl rfl
  exact slot


private theorem upper_layout : Layout 3 (palette 3 (first++extra)) [low] 0 1 1 1 top := by
  refine ⟨?_,by decide,?_,?_,?_,?_,?_,?_⟩
  · simp [top,single,Packed,Grid,Window,Group.slots,Group.width]
  · simp [top,single]
  · simp [top,single]
  · simp [top,single]
  · intro c hc
    simp only [top,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact .inr ⟨low,by simp,0,Nat.le_refl _,previous⟩
    · exact .inl (all_has 4 (.inl rfl))
  · simp [top,single]
  · intro y hy
    have eq : y=344 := by simpa [top] using hy
    exact .inl (all_has y (.inr eq))

private theorem upper_step : Next 3 (palette 3 (first++extra)) 500 [low] high := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · exact ⟨by decide,by trivial⟩
  intro b hb
  simp [high] at hb
  subst b
  exact ⟨1,1,1,upper_layout⟩

private theorem plan : Planned 3 500 (first++extra) [high,low] := by
  have older : Planned 3 500 first [low] :=
    .step (.seed []) first low lower_step (by simp [low,bottom,Short,single])
  exact .step older extra high upper_step (by simp [high,top,Short,single])

/-- In chronological order the chain contains 4, 38, 344, 500 and
an observed value 54136 at the lower layer, before ending at 4265360604. -/
theorem nested :
    ∃ xs : List Nat, Path 3 xs ∧ Chain 3 xs ∧ xs.headD 1=4265360604 ∧
      xs.length≤44 ∧ List.Sublist [344,38,4] xs ∧ 500∈xs ∧ 54136∈xs := by
  obtain ⟨xs,h,bound⟩ := plan.tight (r:=6) (by decide) good (by decide) (by decide)
  change xs.length+1≤45 at bound
  have start : 500∈1::xs := h.prefixValue
  have label : 54136∈1::xs :=
    use_label (h.labels low (by simp)) previous
  exact ⟨xs,h.star,h.ordinary,h.endpoint,by omega,h.prescribed,by simpa using start,
    by simpa using label⟩


/-- An explicit implementation of the same example. Every row adds
its listed operands to the current endpoint. The general 44-step bound
overestimates the realized cost, because many digits are zero. -/
def rows : List (List Nat) :=
  [[1,1],[1],[4,4],[12,12],[1,1],[38,38],[114,114],[1,1],
   [114,38],[4],
   [1],[501,501],[1503,1503],[4509,4],[9022,9022],[27066,4],[38],
   [1],[54175,54175],[162525,162525],[487575,487575],[1462725,1462725],
   [4388175,4388175],[13164525,13164525],[39493575,39493575],
   [118480725,118480725],[355442175,4],[710884354,710884354],
   [2132653062,54136],[344]]

def results : List Nat :=
  [3,4,12,36,38,114,342,344,496,500,501,1503,4509,9022,27066,
   54136,54174,54175,162525,487575,1462725,4388175,13164525,39493575,
   118480725,355442175,710884354,2132653062,4265360260,4265360604]

theorem thirty : interpret 3 [] rows=some results.reverse ∧
    Path 3 results.reverse ∧ results.length=30 ∧ results.getLast?=some 4265360604 := by
  have run : interpret 3 [] rows=some results.reverse := by decide
  exact ⟨run,(sound .unit run).1,by decide,by decide⟩

end FanIn.Star.Example

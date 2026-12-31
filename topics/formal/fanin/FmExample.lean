import FmConstruct

/-!
A small nonbinary instance, including two consecutive mixed layers.
The example exercises the incoming prefix, both harvested label types,
their use in a later block, a borrowed digit, and positive translations.
There is no enumeration or external decision procedure.
-/
namespace FanIn.Mixed.Example
open FanIn.Tail

private def book : List Entry := [⟨1,1,5⟩]
private def single (p y : Nat) : Group := ⟨⟨p,y⟩,[],0⟩
private def triple (p y : Nat) : Group :=
  ⟨⟨p,y⟩,[⟨p+2,y⟩,⟨p+4,y⟩],1⟩

private def bottom : Block :=
  ⟨16,[single 0 1,single 2 1,triple 4 1,triple 10 1],[1]⟩
private def low : Layer := ⟨1420512249,1,0,1,[bottom]⟩

private def top : Block :=
  ⟨8,[single 0 1420512247,triple 2 3007],[1,1]⟩
private def high : Layer := ⟨19812079806395949111,0,12,1,[top]⟩

private theorem lower_grid : Packed 2 1 bottom.S 0 bottom.gs := by
  simp [bottom,single,triple,Packed,Grid,Window,Group.slots,Group.width]

private theorem upper_grid : Packed 2 1 top.S 0 top.gs := by
  simp [top,single,triple,Packed,Grid,Window,Group.slots,Group.width]

private theorem lower_layout : Layout 3 book [] 1 2 1 5 bottom := by
  refine ⟨lower_grid,by decide,?_,?_,?_,?_,?_,?_⟩
  · simp [bottom,single,triple]
  · simp [bottom,single,triple]
  · simp [bottom,single,triple]
  · intro c hc
    simp only [bottom,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> exact .inl (.inl ⟨rfl,rfl⟩)
  · intro c hc t ht
    have stored : Source 3 book [] 5 1 :=
      .inl (.inr ⟨⟨1,1,5⟩,by simp [book],rfl,by decide⟩)
    simp only [bottom,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;>
      simp only [single,triple,List.mem_cons,List.not_mem_nil,or_false] at ht
    all_goals first | contradiction | rcases ht with rfl|rfl <;> exact stored
  · simp [bottom,Source,Stock]

private theorem lower_step : Next 3 book 1 [] low := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · exact ⟨by decide,by trivial⟩
  · intro b hb
    simp [low] at hb
    subst b
    exact ⟨2,1,5,lower_layout⟩


private theorem earlier_long : Label 3 low 5 3007 := by
  have slot : Label 3 low 5
      (emitted 3 bottom.S (target 3 (low.initial 3) []) (triple 10 1) []) :=
    .long (before:=[]) (b:=bottom) (after:=[]) (lower:=triple 4 1)
      (pre:=[single 0 1,single 2 1]) (s:=⟨12,1⟩) (ts:=[⟨14,1⟩])
      rfl (by decide) lower_grid rfl (by decide) rfl
  exact slot

private theorem earlier_short : Label 3 low 0 1420512247 := by
  have slot : Label 3 low 0
      (emitted 3 bottom.S (target 3 (low.initial 3) [])
        (single 0 1) [single 2 1,triple 4 1,triple 10 1]) :=
    .short (before:=[]) (b:=bottom) (after:=[]) (pre:=[])
      rfl (by decide) lower_grid rfl rfl rfl
  exact slot

private theorem upper_layout : Layout 3 book [low] 1 2 1 5 top := by
  refine ⟨upper_grid,by decide,?_,?_,?_,?_,?_,?_⟩
  · simp [top,single,triple]
  · simp [top,single,triple]
  · simp [top,single,triple]
  · intro c hc
    simp only [top,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact .inr ⟨low,by simp,0,by decide,earlier_short⟩
    · exact .inr ⟨low,by simp,5,by decide,earlier_long⟩
  · intro c hc t ht
    simp only [top,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · contradiction
    · simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl <;> exact .inr ⟨low,by simp,5,by decide,earlier_long⟩
  · simp [top,Source,Stock]

private theorem upper_step : Next 3 book 1 [low] high := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · exact ⟨by decide,by trivial⟩
  · intro b hb
    simp [high] at hb
    subst b
    exact ⟨2,1,5,upper_layout⟩

theorem nested :
    ∃ chain, chain.length≤69 ∧ Strict 3 66 19812079806395949111 chain := by
  have plan : Scheduled 3 book 1 [high,low] := ⟨⟨by trivial,lower_step⟩,upper_step⟩
  have ok : ∀ e∈book, e.ok 3 := by simp [book,Entry.ok]
  have start : Stock book 0 1 := .inl ⟨rfl,rfl⟩
  exact addition_chain (by decide) ok start plan

end FanIn.Mixed.Example

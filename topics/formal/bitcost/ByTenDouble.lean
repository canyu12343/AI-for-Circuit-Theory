import ByTenGates
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

theorem legal_fan (start:Legal l) (all:∀c∈g,Ready l c) : Legal (g++l):=by
  induction g with
  | nil=>exact start
  | cons c g ih=>
    obtain ⟨ok,x,y⟩:=all c List.mem_cons_self
    have prep:=ih (fun d m=>all d (List.mem_cons_of_mem _ m))
    have sub:1::labels l⊆1::labels (g++l):=by
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      rw [labels,List.map_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
    exact .step prep (sub x) (sub y) ok

def layers (a:Nat) (z:Int) : Nat :=
  if z=1 then 0 else
    if span z=2 ∨ span z=4 ∨ span z=a+4 ∨ span z=a+14 then 1 else 2

theorem layer_M (a:Nat) (hi:2≤i) :
    layers a (M i)=if i=2 ∨ i=4 ∨ i=a+4 ∨ i=a+14 then 1 else 2:=by
  have ne:M i≠1:=fun e=>by have:=M_eq1 e;omega
  rw [layers,ite_eq_right ne,span_M hi]

theorem start_stage (ha:20≤a) :
    Levels (starts a) (layers a) 2:=by
  have z:layers a 1=0:=by simp [layers]
  have q:layers a 3=1:=layer_M a (i:=2) (by decide) |>.trans (ite_eq_left (.inl rfl))
  intro c m
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · simp [direct,z,layer_M _ (show 2≤a+14 by omega)]
  · simp [direct,z,layer_M _ (show 2≤a+4 by omega)]
  · simp [direct,z,layer_M _ (show 2≤4 by decide)]
  simp [helper,z,q]

theorem fan_stage (ha:20≤a) (hub:j=a+4 ∨ j=a+14) :
    Levels (fan j) (layers a) 2:=by
  have up:layers a (M j)=1:=by rw [layer_M _ (by omega),ite_eq_left (by omega)]
  have two:layers a (M 2)=1:=by rw [layer_M _ (by decide),ite_eq_left (by omega)]
  have four:layers a (M 4)=1:=by rw [layer_M _ (by decide),ite_eq_left (by omega)]
  have endp:∀i:Nat,(i=j+4 ∨ i=j+2 ∨ i=j-2 ∨ i=j-4)→layers a (M i)=2:=by
    intro i h
    rw [layer_M _ (by omega),ite_eq_right (by omega)]
  intro c m
  simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;>
    simp only [climb,drop,show j-2+2=j by omega,show j-4+4=j by omega,up,two,four,
      endp (j+4) (by omega),endp (j+2) (by omega),endp (j-2) (by omega),endp (j-4) (by omega)] <;>
    omega

theorem double_stage (ha:20≤a) : Staged (double a) 2:=by
  refine ⟨layers a,by simp [layers],?_⟩
  intro c m
  rw [double,List.mem_append,List.mem_append] at m
  rcases m with (m|m)|m
  · exact fan_stage ha (.inr rfl) c m
  · exact fan_stage ha (.inl rfl) c m
  exact start_stage ha c m

theorem double_targets (ha:20≤a) : targets a 10⊆1::labels (double a):=by
  intro x m
  obtain ⟨i,hi,rfl⟩:=member m
  have e:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9:=by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [double,starts,fan,climb,drop,direct,labels,show a+14-2=a+12 by omega,
      show a+14-4=a+10 by omega,show a+4-2=a+2 by omega]

theorem double_base (ha:20≤a) (hw:w=a+18) (hn:w≤n) :
    Solves (double a) (targets a 10) ∧ Fits (double a) w ∧
    total (delta n) (double a)=2*(w:Int)-2:=by
  obtain ⟨s,f,p⟩:=starts_ok ha hw hn
  obtain ⟨r0,f0,q0⟩:=ready_fan ha hw hn (.inl rfl)
  obtain ⟨r1,f1,q1⟩:=ready_fan ha hw hn (.inr rfl)
  rw [double]
  refine ⟨⟨legal_fan s ?_,double_targets ha⟩,?_,?_⟩
  · intro c m
    exact (List.mem_append.mp m).elim (r1 c) (r0 c)
  · intro c m
    rcases List.mem_append.mp m with m|m
    · exact (List.mem_append.mp m).elim (f1 c) (f0 c)
    exact f c m
  rw [sum_cat,sum_cat,p,q0,q1]
  omega

theorem double_len (a:Nat) : (double a).length=12:=rfl

theorem double_price {B:Int} {f:Cell→Int} (ha:20≤a) (hw:w=a+18) (hn:w≤n)
    (p:AddRight n B f) :
    total f (double a)=price2 10 w B:=by
  have r:∀c∈double a,c.r=0:=by
    intro c m
    simp only [double,fan,starts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with ((rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl))|(rfl|rfl|rfl|rfl) <;> rfl
  rw [equal_tariff p r,double_len,(double_base ha hw hn).2.2]
  unfold price2;rw [Int.add_sub_assoc]
  rfl

#print axioms double_stage
#print axioms double_base
#print axioms double_price
end WordBits.Two

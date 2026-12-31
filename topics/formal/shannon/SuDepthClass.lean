import SuDepthFold

/-!
Compile one distance class. A class of positive tag with u entries is
compressed down to k packets and duplicated in exactly u gates. Its
last k outputs will also be charged at most once each during assembly.
-/
namespace Shift.Positive

private theorem duplicate_all {cap b s : Nat} {a : Plan} {l : List Packet}
    (hs : 0<s) (ok : Timed cap a) (all : Bin b a l)
    (lim : cash Packet.raw l + 2^s*cash Packet.raw l ≤ cap) :
    ∃ c : Plan, Timed cap c ∧ a ⊆ c ∧ c.length = a.length+l.length ∧
      Bin b c (l.map (Packet.duplicate s)) ∧
      cash Packet.raw (l.map (Packet.duplicate s)) =
        cash Packet.raw l + 2^s*cash Packet.raw l ∧
      cash Packet.room (l.map (Packet.duplicate s)) = 2*cash Packet.room l ∧
      (l.map (Packet.duplicate s)).map Packet.pos = l.map Packet.pos := by
  induction l with
  | nil => exact ⟨a,ok,fun _ h => h,by simp,by simp [Bin],by simp,by simp,by simp⟩
  | cons p l ih =>
    rw [cash_cons,Nat.mul_add] at lim
    obtain ⟨c,okc,sub,len,bin,eq,room,ids⟩ :=
      ih (fun z hz => all _ (List.mem_cons_of_mem _ hz)) (by omega)
    obtain ⟨row,hr,hp⟩ := ((all p (List.mem_cons_self ..)).mono sub).duplicate okc hs (by omega)
    refine ⟨row::c,hr,fun _ h => List.mem_cons_of_mem _ (sub h),?_,?_,?_,?_,?_⟩
    · simp only [List.length_cons]; omega
    · intro k hk
      rw [List.map_cons] at hk
      rcases List.mem_cons.mp hk with rfl|h
      · exact hp
      · exact (bin k h).mono (fun _ ht => List.mem_cons_of_mem _ ht)
    · rw [List.map_cons,cash_cons,eq,cash_cons,Nat.mul_add]
      dsimp only [Packet.duplicate]
      omega
    · rw [List.map_cons,cash_cons,room,cash_cons]
      dsimp only [Packet.duplicate,Packet.room]
      rw [Nat.pow_succ]
      omega
    · rw [List.map_cons,List.map_cons,ids,List.map_cons]
      rfl

def Out (cap b : Nat) (a : Plan) (l : List Entry) (extra : Nat) : Prop :=
  ∃ (c : Plan) (r : List Packet),
    Timed cap c ∧ a ⊆ c ∧ c.length+r.length ≤ a.length+l.length+extra ∧
    Bin b c r ∧ (r.map Packet.pos).Nodup ∧ r.map Packet.pos ⊆ l.map Entry.pos ∧
    cash Packet.raw r = total (Entry.value b) l ∧ cash Packet.room r ≤ 2*total Entry.mass l

theorem plain_packets {cap b : Nat} {a : Plan} {l : List Entry}
    (ok : Timed cap a) (tab : ReadyTable cap b a) (dig : Digits b l)
    (dist : (l.map Entry.pos).Nodup) (lim : total (Entry.value b) l ≤ cap)
    (zero : ∀ e ∈ l, e.tag=0) : Out cap b a l 0 := by
  have eq := total_tag b zero
  simp only [repeatAt,ite_true] at eq
  rw [eq] at lim
  obtain ⟨all,pc,vals,ids⟩ := packets tab dig lim
  refine ⟨a,l.map (Entry.pkt b),ok,fun _ h => h,by simp,all,?_,?_,vals.trans eq.symm,?_⟩
  · rw [ids]; exact dist
  · rw [ids]; exact fun _ h => h
  · have m : total Entry.mass l = total (fun e => wt e.digit) l := by
      unfold total
      rw [List.map_congr_left (f:=Entry.mass) (g:=fun e => wt e.digit)
        (fun e he => by simp [Entry.mass,zero e he])]
    rw [m]
    exact pc

theorem class_packets {cap b t d : Nat} {a : Plan} {l : List Entry}
    (hb : 0<b) (ht : 0<t)
    (ok : Timed cap a) (tab : ReadyTable cap b a) (dig : Digits b l)
    (dist : (l.map Entry.pos).Nodup) (lim : total (Entry.value b) l ≤ cap)
    (tags : ∀ e ∈ l, e.tag=t)
    (size : total Entry.mass l ≤ 2^d) : Out cap b a l (d+1) := by
  have eq := total_tag b tags
  simp only [repeatAt,Nat.ne_of_gt ht,ite_false] at eq
  have mass : total Entry.mass l = 2*total (fun e => wt e.digit) l := by
    clear lim eq dist dig size
    induction l with
    | nil => simp
    | cons z l ih =>
      have one := tags _ (List.mem_cons_self ..)
      have tail := ih (fun _ he => tags _ (List.mem_cons_of_mem _ he))
      rw [total_cons,total_cons,tail]
      simp only [Entry.mass,one,Nat.ne_of_gt ht,ite_false]
      omega
  have small : total (Entry.low b) l ≤ cap := by omega
  obtain ⟨all,pc,vals,ids⟩ := packets tab dig small
  obtain ⟨c,r,tc,ac,pr,br,dr,sr,vr,cr,nr⟩ :=
    compress (d:=d) ok all (by rw [ids]; exact dist) (by rw [vals]; exact small) (by omega)
  have vr' := vr.trans vals
  have limit : cash Packet.raw r + 2^(b*t)*cash Packet.raw r ≤ cap := by
    rw [vr',←eq]; exact lim
  obtain ⟨f,tf,cf,price,final,val,charge,index⟩ :=
    duplicate_all (Nat.mul_pos hb ht) tc br limit
  refine ⟨f,r.map (Packet.duplicate (b*t)),tf,fun _ ha => cf (ac ha),?_,final,?_,?_,?_,?_⟩
  · rw [List.length_map] at pr ⊢
    omega
  · rw [index]; exact dr
  · rw [index,←ids]; exact sr
  · rw [val,vr',←eq]
  · rw [charge,cr]
    omega

end Shift.Positive

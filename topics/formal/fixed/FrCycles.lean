import FrEdges

/-! Short directed cycles use the four-address hypothesis. The offset change within
a group is at most 4480. On each crossing the expanded positions differ by at most
896. Four crossings cost at most 21504, strictly less than the address spacing. -/
namespace Fixed.Four.Book

variable {B : Book} {l : List Token} {u v w z : Vertex l}

private theorem perm3 {a b c d e f : Int}
    (ha : B.Valid a) (hb : B.Valid b) (hc : B.Valid c)
    (hd : B.Valid d) (he : B.Valid e) (hf : B.Valid f)
    (lo : a + b + c ≤ d + e + f + 16128)
    (hi : d + e + f ≤ a + b + c + 16128) : [a,b,c].Perm [d,e,f] := by
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.dvd_sub (Int.dvd_add (Int.dvd_add ha.dvd hb.dvd) hc.dvd)
       (Int.dvd_add (Int.dvd_add hd.dvd he.dvd) hf.dvd)) (by omega)
  have p := B.four [a,a,b,c] [a,d,e,f] rfl rfl
    (by simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ha,ha,hb,hc⟩)
    (by simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ha,hd,he,hf⟩)
    (by simp; omega)
  exact p.cons_inv

private theorem perm4 {a b c d e f g h : Int}
    (ha : B.Valid a) (hb : B.Valid b) (hc : B.Valid c) (hd : B.Valid d)
    (he : B.Valid e) (hf : B.Valid f) (hg : B.Valid g) (hh : B.Valid h)
    (lo : a + b + c + d ≤ e + f + g + h + 21504)
    (hi : e + f + g + h ≤ a + b + c + d + 21504) : [a,b,c,d].Perm [e,f,g,h] := by
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.dvd_sub (Int.dvd_add (Int.dvd_add (Int.dvd_add ha.dvd hb.dvd) hc.dvd) hd.dvd)
       (Int.dvd_add (Int.dvd_add (Int.dvd_add he.dvd hf.dvd) hg.dvd) hh.dvd)) (by omega)
  exact B.four [a,b,c,d] [e,f,g,h] rfl rfl
    (by simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ha,hb,hc,hd⟩)
    (by simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨he,hf,hg,hh⟩)
    (by simp; omega)

theorem cycle3 (len : l.length ≤ 6) (a : B.Edge u v) (b : B.Edge v w) (c : B.Edge w u) :
    [B.label u v, B.label v w, B.label w u].Perm
    [B.label v u, B.label w v, B.label u w] := by
  have ha := a.touch len
  have hb := b.touch len
  have hc := c.touch len
  have p := perm3 ha.valid hb.valid hc.valid ha.rev.valid hb.rev.valid hc.rev.valid
  obtain ⟨_,x,y,ux,vy,_,_,s⟩ := ha
  obtain ⟨_,t,r,vt,wr,_,_,q⟩ := hb
  obtain ⟨_,j,k,wj,uk,_,_,d⟩ := hc
  simp only [near, Term.atAddr] at s q d
  apply p
  · have := vy.close vt len
    have := wr.close wj len
    have := uk.close ux len
    omega
  · have := vt.close vy len
    have := wj.close wr len
    have := ux.close uk len
    omega

theorem cycle4 (len : l.length ≤ 6)
    (a : B.Edge u v) (b : B.Edge v w) (c : B.Edge w z) (d : B.Edge z u) :
    [B.label u v, B.label v w, B.label w z, B.label z u].Perm
    [B.label v u, B.label w v, B.label z w, B.label u z] := by
  have ha := a.touch len
  have hb := b.touch len
  have hc := c.touch len
  have hd := d.touch len
  have p := perm4 ha.valid hb.valid hc.valid hd.valid ha.rev.valid hb.rev.valid
    hc.rev.valid hd.rev.valid
  obtain ⟨_,x,y,ux,vy,_,_,s⟩ := ha
  obtain ⟨_,t,r,vt,wr,_,_,q⟩ := hb
  obtain ⟨_,j,k,wj,zk,_,_,f⟩ := hc
  obtain ⟨_,m,n,zm,un,_,_,g⟩ := hd
  simp only [near, Term.atAddr] at s q f g
  apply p
  · have := vy.close vt len
    have := wr.close wj len
    have := zk.close zm len
    have := un.close ux len
    omega
  · have := vt.close vy len
    have := wj.close wr len
    have := zm.close zk len
    have := ux.close un len
    omega

end Fixed.Four.Book

import BzLowpass

/- Lowpass 15 with both 3 and 9 mandatory. -/
namespace WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def paired : List Int := 9::augmented

def q27 (z:Int) : Int :=
  if z=3 then -2 else
  if z=5 then -4 else
  if z=7 then -3 else
  if z=9 then -3 else
  if z=13 then -2 else
  if z=27 then 1 else
  if z=43 then 1 else
  if z=45 then -1 else
  if z=61 then 1 else
  if z=79 then 4 else
  if z=93 then 1 else
  if z=101 then -2 else
  if z=103 then 2 else
  if z=113 then 2 else
  if z=199 then 2 else
  if z=331 then 4 else
  if z=333 then 3 else
  if z=1097 then 5 else
  if z=1197 then 4 else
  0

def cuts27 : List Cut := [
  ([101,613],4),
  ([61,93],1),
  ([45,1197],1),
  ([27,43,331],1),
  ([13,333],1),
  ([13,45,333,1197],1),
  ([9,137],1),
  ([9,137,1097],1),
  ([9,41,137,1097],1),
  ([7,103,199],2),
  ([5,133],2),
  ([5,21,53,101,133,613],1),
  ([5,13,21,45,53,61,93,101,133,333,613,1197],1),
  ([3,19],1),
  ([3,19,27,43,331],1)]

def lp27 : Net := [
  ⟨3,199,6,0,.minusL,7⟩,
  ⟨3,103,5,0,.plus,199⟩,
  ⟨1,61,5,0,.plus,93⟩,
  ⟨9,45,7,0,.plus,1197⟩,
  ⟨1,101,9,0,.plus,613⟩,
  ⟨9,43,5,0,.plus,331⟩,
  ⟨3,79,3,0,.plus,103⟩,
  ⟨1,45,4,0,.plus,61⟩,
  ⟨5,13,6,0,.plus,333⟩,
  ⟨1,133,5,0,.minusL,101⟩,
  ⟨13,27,2,0,.plus,79⟩,
  ⟨1,21,5,0,.plus,53⟩,
  ⟨1,13,5,0,.plus,45⟩,
  ⟨1,27,4,0,.plus,43⟩,
  ⟨17,9,6,0,.plus,1097⟩,
  ⟨1,9,7,0,.plus,137⟩,
  ⟨1,5,7,0,.plus,133⟩,
  ⟨3,17,5,0,.plus,113⟩,
  ⟨1,9,5,0,.plus,41⟩,
  ⟨3,3,3,0,.plus,27⟩,
  ⟨1,5,4,0,.plus,21⟩,
  ⟨1,3,4,0,.plus,19⟩,
  ⟨1,5,3,0,.plus,13⟩,
  ⟨1,1,3,0,.plus,9⟩,
  ⟨1,1,1,0,.plus,3⟩,
  ⟨1,1,4,0,.plus,17⟩,
  ⟨1,1,2,0,.plus,5⟩]

def eta27 (z:Int) : Nat :=
  if z=3 then 1 else
  if z=5 then 1 else
  if z=7 then 6 else
  if z=9 then 1 else
  if z=13 then 2 else
  if z=17 then 1 else
  if z=19 then 2 else
  if z=21 then 2 else
  if z=27 then 2 else
  if z=41 then 2 else
  if z=43 then 3 else
  if z=45 then 3 else
  if z=53 then 3 else
  if z=61 then 3 else
  if z=79 then 3 else
  if z=93 then 4 else
  if z=101 then 2 else
  if z=103 then 4 else
  if z=113 then 2 else
  if z=133 then 2 else
  if z=137 then 2 else
  if z=199 then 5 else
  if z=331 then 4 else
  if z=333 then 3 else
  if z=613 then 3 else
  if z=1097 then 2 else
  if z=1197 then 4 else
  0

def check27 := strengthened q27 cuts27 eta27

theorem labels27 : (1::paired).Nodup:=by decide +kernel
theorem widths27 : (1::paired).all ready=true:=by decide +kernel
theorem active27 : cuts27.all (active paired)=true:=by decide +kernel
theorem lower27 : (paired.map q27).sum+demand cuts27=33:=by decide +kernel
#print axioms lower27
end WordBits.Lowpass

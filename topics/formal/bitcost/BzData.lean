import BzNormalize

/- Lowpass 15. Rémi Garcia's dissertation, appendix B.1, p. 143.
   Labels are exactly the tabulated positive odd coefficients.
   Cell lists are in reverse evaluation order as in WordBits.Legal. -/
namespace WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def filter15 : List Int := [5,7,13,17,19,21,27,41,43,45,53,61,79,93,101,103,113,133,137,199,331,333,613,1097,1197]
def augmented : List Int := 3::filter15

def q25 (z:Int) : Int :=
  if z=5 then -4 else
  if z=7 then 1 else
  if z=13 then -2 else
  if z=19 then 2 else
  if z=27 then 1 else
  if z=41 then 3 else
  if z=43 then 1 else
  if z=61 then 1 else
  if z=79 then 4 else
  if z=93 then 1 else
  if z=101 then -2 else
  if z=103 then 5 else
  if z=113 then 3 else
  if z=137 then 5 else
  if z=199 then 6 else
  if z=331 then 5 else
  if z=333 then 3 else
  if z=1097 then 8 else
  if z=1197 then 5 else
  0

def cuts25 : List Cut := [
  ([101,613],4),
  ([61,93],1),
  ([27,43,331],1),
  ([19,27,43],1),
  ([13,333],1),
  ([13,45,333,1197],1),
  ([5,133],2),
  ([5,101,133,613],1),
  ([5,13,21,45,53,101,133,613],1)]

def lp25 : Net := [
  ⟨7,1,4,0,.plus,113⟩,
  ⟨27,333,5,0,.plus,1197⟩,
  ⟨19,27,4,0,.plus,331⟩,
  ⟨13,27,2,0,.plus,79⟩,
  ⟨1,27,4,0,.plus,43⟩,
  ⟨5,27,2,0,.minusL,7⟩,
  ⟨1,19,3,0,.plus,27⟩,
  ⟨53,93,1,0,.plus,199⟩,
  ⟨21,103,2,0,.minusL,19⟩,
  ⟨21,61,1,0,.plus,103⟩,
  ⟨1,61,5,0,.plus,93⟩,
  ⟨1,101,9,0,.plus,613⟩,
  ⟨1,45,4,0,.plus,61⟩,
  ⟨137,1,3,0,.plus,1097⟩,
  ⟨5,13,6,0,.plus,333⟩,
  ⟨1,133,5,0,.minusL,101⟩,
  ⟨1,21,5,0,.plus,53⟩,
  ⟨1,13,5,0,.plus,45⟩,
  ⟨17,1,3,0,.plus,137⟩,
  ⟨1,5,7,0,.plus,133⟩,
  ⟨5,1,3,0,.plus,41⟩,
  ⟨1,5,4,0,.plus,21⟩,
  ⟨1,5,3,0,.plus,13⟩,
  ⟨1,1,4,0,.plus,17⟩,
  ⟨1,1,2,0,.plus,5⟩]


def q26 (z:Int) : Int :=
  if z=3 then -2 else
  if z=5 then -4 else
  if z=7 then -3 else
  if z=13 then -2 else
  if z=27 then 1 else
  if z=41 then 1 else
  if z=43 then 1 else
  if z=61 then 1 else
  if z=79 then 4 else
  if z=93 then 1 else
  if z=101 then -2 else
  if z=103 then 2 else
  if z=113 then 2 else
  if z=137 then 2 else
  if z=199 then 2 else
  if z=331 then 5 else
  if z=333 then 3 else
  if z=1097 then 8 else
  if z=1197 then 5 else
  0

def cuts26 : List Cut := [
  ([101,613],4),
  ([61,93],1),
  ([41,137],1),
  ([27,43,331],1),
  ([13,333],1),
  ([13,45,333,1197],1),
  ([7,103,199],2),
  ([5,133],2),
  ([5,21,53,101,133,613],1),
  ([5,13,21,45,53,61,93,101,133,333,613,1197],1),
  ([3,19],1),
  ([3,19,27,43,331],1)]

def lp26 : Net := [
  ⟨3,199,6,0,.minusL,7⟩,
  ⟨3,103,5,0,.plus,199⟩,
  ⟨1,61,5,0,.plus,93⟩,
  ⟨27,333,5,0,.plus,1197⟩,
  ⟨137,1,3,0,.plus,1097⟩,
  ⟨1,101,9,0,.plus,613⟩,
  ⟨3,79,3,0,.plus,103⟩,
  ⟨1,45,4,0,.plus,61⟩,
  ⟨5,13,6,0,.plus,333⟩,
  ⟨19,27,4,0,.plus,331⟩,
  ⟨3,41,5,0,.plus,137⟩,
  ⟨1,133,5,0,.minusL,101⟩,
  ⟨13,27,2,0,.plus,79⟩,
  ⟨1,21,5,0,.plus,53⟩,
  ⟨1,13,5,0,.plus,45⟩,
  ⟨1,27,4,0,.plus,43⟩,
  ⟨1,5,7,0,.plus,133⟩,
  ⟨3,17,5,0,.plus,113⟩,
  ⟨3,17,3,0,.plus,41⟩,
  ⟨3,3,3,0,.plus,27⟩,
  ⟨1,5,4,0,.plus,21⟩,
  ⟨1,3,4,0,.plus,19⟩,
  ⟨1,5,3,0,.plus,13⟩,
  ⟨1,1,1,0,.plus,3⟩,
  ⟨1,1,4,0,.plus,17⟩,
  ⟨1,1,2,0,.plus,5⟩]


theorem labels25 : (1::filter15).Nodup:=by decide +kernel
theorem labels26 : (1::augmented).Nodup:=by decide +kernel

theorem widths25 : (1::filter15).all ready=true:=by decide +kernel
theorem widths26 : (1::augmented).all ready=true:=by decide +kernel

theorem active25 : cuts25.all (active filter15)=true:=by decide +kernel
theorem active26 : cuts26.all (active augmented)=true:=by decide +kernel

theorem lower25 : (filter15.map q25).sum+demand cuts25=59:=by decide +kernel
theorem lower26 : (augmented.map q26).sum+demand cuts26=42:=by decide +kernel

#print axioms lower25
#print axioms lower26
end WordBits.Lowpass

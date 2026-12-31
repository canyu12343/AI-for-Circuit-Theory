import BzPot
namespace WordBits.Lowpass
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/- Splitting the calculation by row keeps each kernel reduction small. -/
private theorem checked25_1 : rowTest (1::filter15) check25 1=true:=by decide +kernel
private theorem checked25_5 : rowTest (1::filter15) check25 5=true:=by decide +kernel
private theorem checked25_7 : rowTest (1::filter15) check25 7=true:=by decide +kernel
private theorem checked25_13 : rowTest (1::filter15) check25 13=true:=by decide +kernel
private theorem checked25_17 : rowTest (1::filter15) check25 17=true:=by decide +kernel
private theorem checked25_19 : rowTest (1::filter15) check25 19=true:=by decide +kernel
private theorem checked25_21 : rowTest (1::filter15) check25 21=true:=by decide +kernel
private theorem checked25_27 : rowTest (1::filter15) check25 27=true:=by decide +kernel
private theorem checked25_41 : rowTest (1::filter15) check25 41=true:=by decide +kernel
private theorem checked25_43 : rowTest (1::filter15) check25 43=true:=by decide +kernel
private theorem checked25_45 : rowTest (1::filter15) check25 45=true:=by decide +kernel
private theorem checked25_53 : rowTest (1::filter15) check25 53=true:=by decide +kernel
private theorem checked25_61 : rowTest (1::filter15) check25 61=true:=by decide +kernel
private theorem checked25_79 : rowTest (1::filter15) check25 79=true:=by decide +kernel
private theorem checked25_93 : rowTest (1::filter15) check25 93=true:=by decide +kernel
private theorem checked25_101 : rowTest (1::filter15) check25 101=true:=by decide +kernel
private theorem checked25_103 : rowTest (1::filter15) check25 103=true:=by decide +kernel
private theorem checked25_113 : rowTest (1::filter15) check25 113=true:=by decide +kernel
private theorem checked25_133 : rowTest (1::filter15) check25 133=true:=by decide +kernel
private theorem checked25_137 : rowTest (1::filter15) check25 137=true:=by decide +kernel
private theorem checked25_199 : rowTest (1::filter15) check25 199=true:=by decide +kernel
private theorem checked25_331 : rowTest (1::filter15) check25 331=true:=by decide +kernel
private theorem checked25_333 : rowTest (1::filter15) check25 333=true:=by decide +kernel
private theorem checked25_613 : rowTest (1::filter15) check25 613=true:=by decide +kernel
private theorem checked25_1097 : rowTest (1::filter15) check25 1097=true:=by decide +kernel
private theorem checked25_1197 : rowTest (1::filter15) check25 1197=true:=by decide +kernel

theorem all25 : Exhaust (1::filter15) check25:=by
  refine ⟨by decide +kernel,?_⟩
  exact join checked25_1 (
    join checked25_5 (
    join checked25_7 (
    join checked25_13 (
    join checked25_17 (
    join checked25_19 (
    join checked25_21 (
    join checked25_27 (
    join checked25_41 (
    join checked25_43 (
    join checked25_45 (
    join checked25_53 (
    join checked25_61 (
    join checked25_79 (
    join checked25_93 (
    join checked25_101 (
    join checked25_103 (
    join checked25_113 (
    join checked25_133 (
    join checked25_137 (
    join checked25_199 (
    join checked25_331 (
    join checked25_333 (
    join checked25_613 (
    join checked25_1097 (
    join checked25_1197 (rfl))))))))))))))))))))))))))

#print axioms all25
end WordBits.Lowpass

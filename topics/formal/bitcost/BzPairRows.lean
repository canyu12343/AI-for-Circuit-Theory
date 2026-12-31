import BzPairData
namespace WordBits.Lowpass
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/- Splitting the calculation by row keeps each kernel reduction small. -/
private theorem checked27_1 : rowTest (1::paired) check27 1=true:=by decide +kernel
private theorem checked27_9 : rowTest (1::paired) check27 9=true:=by decide +kernel
private theorem checked27_3 : rowTest (1::paired) check27 3=true:=by decide +kernel
private theorem checked27_5 : rowTest (1::paired) check27 5=true:=by decide +kernel
private theorem checked27_7 : rowTest (1::paired) check27 7=true:=by decide +kernel
private theorem checked27_13 : rowTest (1::paired) check27 13=true:=by decide +kernel
private theorem checked27_17 : rowTest (1::paired) check27 17=true:=by decide +kernel
private theorem checked27_19 : rowTest (1::paired) check27 19=true:=by decide +kernel
private theorem checked27_21 : rowTest (1::paired) check27 21=true:=by decide +kernel
private theorem checked27_27 : rowTest (1::paired) check27 27=true:=by decide +kernel
private theorem checked27_41 : rowTest (1::paired) check27 41=true:=by decide +kernel
private theorem checked27_43 : rowTest (1::paired) check27 43=true:=by decide +kernel
private theorem checked27_45 : rowTest (1::paired) check27 45=true:=by decide +kernel
private theorem checked27_53 : rowTest (1::paired) check27 53=true:=by decide +kernel
private theorem checked27_61 : rowTest (1::paired) check27 61=true:=by decide +kernel
private theorem checked27_79 : rowTest (1::paired) check27 79=true:=by decide +kernel
private theorem checked27_93 : rowTest (1::paired) check27 93=true:=by decide +kernel
private theorem checked27_101 : rowTest (1::paired) check27 101=true:=by decide +kernel
private theorem checked27_103 : rowTest (1::paired) check27 103=true:=by decide +kernel
private theorem checked27_113 : rowTest (1::paired) check27 113=true:=by decide +kernel
private theorem checked27_133 : rowTest (1::paired) check27 133=true:=by decide +kernel
private theorem checked27_137 : rowTest (1::paired) check27 137=true:=by decide +kernel
private theorem checked27_199 : rowTest (1::paired) check27 199=true:=by decide +kernel
private theorem checked27_331 : rowTest (1::paired) check27 331=true:=by decide +kernel
private theorem checked27_333 : rowTest (1::paired) check27 333=true:=by decide +kernel
private theorem checked27_613 : rowTest (1::paired) check27 613=true:=by decide +kernel
private theorem checked27_1097 : rowTest (1::paired) check27 1097=true:=by decide +kernel
private theorem checked27_1197 : rowTest (1::paired) check27 1197=true:=by decide +kernel

theorem all27 : Exhaust (1::paired) check27:=by
  refine ⟨by decide +kernel,?_⟩
  exact join checked27_1 (
    join checked27_9 (
    join checked27_3 (
    join checked27_5 (
    join checked27_7 (
    join checked27_13 (
    join checked27_17 (
    join checked27_19 (
    join checked27_21 (
    join checked27_27 (
    join checked27_41 (
    join checked27_43 (
    join checked27_45 (
    join checked27_53 (
    join checked27_61 (
    join checked27_79 (
    join checked27_93 (
    join checked27_101 (
    join checked27_103 (
    join checked27_113 (
    join checked27_133 (
    join checked27_137 (
    join checked27_199 (
    join checked27_331 (
    join checked27_333 (
    join checked27_613 (
    join checked27_1097 (
    join checked27_1197 (rfl))))))))))))))))))))))))))))

#print axioms all27
end WordBits.Lowpass

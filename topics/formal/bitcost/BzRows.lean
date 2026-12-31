import BzRow25
namespace WordBits.Lowpass
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/- Splitting the calculation by row keeps each kernel reduction small. -/
private theorem checked26_1 : rowTest (1::augmented) check26 1=true:=by decide +kernel
private theorem checked26_3 : rowTest (1::augmented) check26 3=true:=by decide +kernel
private theorem checked26_5 : rowTest (1::augmented) check26 5=true:=by decide +kernel
private theorem checked26_7 : rowTest (1::augmented) check26 7=true:=by decide +kernel
private theorem checked26_13 : rowTest (1::augmented) check26 13=true:=by decide +kernel
private theorem checked26_17 : rowTest (1::augmented) check26 17=true:=by decide +kernel
private theorem checked26_19 : rowTest (1::augmented) check26 19=true:=by decide +kernel
private theorem checked26_21 : rowTest (1::augmented) check26 21=true:=by decide +kernel
private theorem checked26_27 : rowTest (1::augmented) check26 27=true:=by decide +kernel
private theorem checked26_41 : rowTest (1::augmented) check26 41=true:=by decide +kernel
private theorem checked26_43 : rowTest (1::augmented) check26 43=true:=by decide +kernel
private theorem checked26_45 : rowTest (1::augmented) check26 45=true:=by decide +kernel
private theorem checked26_53 : rowTest (1::augmented) check26 53=true:=by decide +kernel
private theorem checked26_61 : rowTest (1::augmented) check26 61=true:=by decide +kernel
private theorem checked26_79 : rowTest (1::augmented) check26 79=true:=by decide +kernel
private theorem checked26_93 : rowTest (1::augmented) check26 93=true:=by decide +kernel
private theorem checked26_101 : rowTest (1::augmented) check26 101=true:=by decide +kernel
private theorem checked26_103 : rowTest (1::augmented) check26 103=true:=by decide +kernel
private theorem checked26_113 : rowTest (1::augmented) check26 113=true:=by decide +kernel
private theorem checked26_133 : rowTest (1::augmented) check26 133=true:=by decide +kernel
private theorem checked26_137 : rowTest (1::augmented) check26 137=true:=by decide +kernel
private theorem checked26_199 : rowTest (1::augmented) check26 199=true:=by decide +kernel
private theorem checked26_331 : rowTest (1::augmented) check26 331=true:=by decide +kernel
private theorem checked26_333 : rowTest (1::augmented) check26 333=true:=by decide +kernel
private theorem checked26_613 : rowTest (1::augmented) check26 613=true:=by decide +kernel
private theorem checked26_1097 : rowTest (1::augmented) check26 1097=true:=by decide +kernel
private theorem checked26_1197 : rowTest (1::augmented) check26 1197=true:=by decide +kernel

theorem all26 : Exhaust (1::augmented) check26:=by
  refine ⟨by decide +kernel,?_⟩
  exact join checked26_1 (
    join checked26_3 (
    join checked26_5 (
    join checked26_7 (
    join checked26_13 (
    join checked26_17 (
    join checked26_19 (
    join checked26_21 (
    join checked26_27 (
    join checked26_41 (
    join checked26_43 (
    join checked26_45 (
    join checked26_53 (
    join checked26_61 (
    join checked26_79 (
    join checked26_93 (
    join checked26_101 (
    join checked26_103 (
    join checked26_113 (
    join checked26_133 (
    join checked26_137 (
    join checked26_199 (
    join checked26_331 (
    join checked26_333 (
    join checked26_613 (
    join checked26_1097 (
    join checked26_1197 (rfl)))))))))))))))))))))))))))

#print axioms all26
end WordBits.Lowpass

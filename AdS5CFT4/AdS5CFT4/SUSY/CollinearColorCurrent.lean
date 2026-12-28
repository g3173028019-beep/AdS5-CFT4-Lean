import AdS5CFT4.Perturbative.CuspColor
import Mathlib.Data.Complex.Basic
/-! # Complex physical polarizations and actual SU(N) colour current
The CP3 trace-pairing inverse on real traceless matrices fixes C_A=N.
Extend that real-linear contraction to the complex spin/polarization
amplitudes by actual real and imaginary matrix components. No adjoint
pre-average replacing N²−1 by N² is introduced. -/
open Matrix Complex Finset
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCut
open AdS5CFT4.Perturbative.NullCusp
def complexDoubleComm {N:ℕ}(A:Matrix (Fin N) (Fin N) ℂ):Matrix (Fin N) (Fin N) ℂ:=
  (doubleComm (A.map Complex.re)).map Complex.ofReal+Complex.I • (doubleComm (A.map Complex.im)).map Complex.ofReal
theorem su_colour {N:ℕ}(h:0<N)(A:Matrix (Fin N) (Fin N) ℂ)(H:A.trace=0):
    complexDoubleComm A=(N:ℂ) • A:=by
  have R:(A.map Complex.re).trace=0:=by
    have T:=congrArg Complex.re H
    simpa [Matrix.trace,Matrix.diag,Complex.re_sum] using T
  have I:(A.map Complex.im).trace=0:=by
    have T:=congrArg Complex.im H
    simpa [Matrix.trace,Matrix.diag,Complex.im_sum] using T
  unfold complexDoubleComm;rw [adjoint_color h _ R,adjoint_color h _ I]
  ext i j
  apply Complex.ext <;>simp [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
#print axioms su_colour
end AdS5CFT4.SUSY.CollinearCut

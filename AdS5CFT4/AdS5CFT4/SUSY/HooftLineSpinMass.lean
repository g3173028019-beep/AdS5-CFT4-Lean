import AdS5CFT4.SUSY.HooftLineSpinPhysicalModes
import AdS5CFT4.SUSY.HooftLineSpinYukawa
/-! For the actual charged Jacobi family the last term ad Φ is
not omitted: its squared value p²/4 exactly cancels the magnetic
shift of the sphere Dirac spectrum. This is the physical local
Gaussian gaugino KK reduction on AdS₂×S², not the dressed
quantum line spectrum. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
def modeData(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ):V32:=
 (spinMinusMode p k n u:ℂ) • v
def modeDerivative(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ):V32:=
 ((deriv (spinMinusMode p k n) u:ℝ):ℂ) • v
def angData(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ):V32:=
 (spinFirst (-1) p ((k:ℝ)+1/2) (spinMinusMode p k n) u:ℂ) • (Y*ᵥv)
def angDerivative(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ):V32:=
 ((deriv (spinFirst (-1) p ((k:ℝ)+1/2) (spinMinusMode p k n)) u:ℝ):ℂ) • (Y*ᵥv)
theorem actual_ang_data(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ)
 (e:spinCh*ᵥv=(-1:ℂ) • v):
 angData p k n v u=ang p ((k:ℝ)+1/2) u (modeData p k n v u) (modeDerivative p k n v u):=by
 unfold angData modeData modeDerivative
 have E:spinCh*ᵥv=(((-1:ℝ):ℂ)) • v:=by simpa using e
 rw [actual_weight_factor p ((k:ℝ)+1/2) u (-1) _ _ v E]
 rfl
theorem actual_mode_data_derivative(p k:ℤ)(n:ℕ)(v:V32){u:ℝ}(h:0<u)(q:u<1):
 HasDerivAt (modeData p k n v) (modeDerivative p k n v u) u:=by
 have D:HasDerivAt (spinMinusMode p k n) (deriv (spinMinusMode p k n) u) u:=
  (actual_mode_derivative (p-1) k n h q).congr_deriv (actual_mode_derivative (p-1) k n h q).deriv.symm
 exact D.ofReal_comp.smul_const v
theorem actual_ang_data_derivative(p k:ℤ)(n:ℕ)(v:V32){u:ℝ}(h:0<u)(q:u<1):
 HasDerivAt (angData p k n v) (angDerivative p k n v u) u:=by
 have D:=actual_mode_derivative (p-1) k n h q
 have DD:=actual_mode_second (p-1) k n h q
 change HasDerivAt (spinMinusMode p k n) _ u at D
 change HasDerivAt (deriv (spinMinusMode p k n)) _ u at DD
 have E:=actual_spin_first_deriv (-1) (p:ℝ) ((k:ℝ)+1/2) h q D DD
 exact E.ofReal_comp.smul_const (Y*ᵥv) |>.congr_deriv (by unfold angDerivative;rw [E.deriv])
theorem actual_combined_mass_mode(p k:ℤ)(n:ℕ)(v:V32){u:ℝ}(h:0<u)(q:u<1)
 (e:spinCh*ᵥv=(-1:ℂ) • v):
 ang p ((k:ℝ)+1/2) u (angData p k n v u+yuk p (modeData p k n v u))
  (angDerivative p k n v u+yuk p (modeDerivative p k n v u))+
 yuk p (angData p k n v u+yuk p (modeData p k n v u))=
 ((-((j (p-1) k n+1/2)^2):ℝ):ℂ) • modeData p k n v u:=by
 rw [actual_combined_square _ _ _ _ _ _ _ (actual_ang_data p k n v u e)]
 unfold angData angDerivative
 have D:=actual_mode_derivative (p-1) k n h q
 have DD:=actual_mode_second (p-1) k n h q
 change HasDerivAt (spinMinusMode p k n) _ u at D
 change HasDerivAt (deriv (spinMinusMode p k n)) _ u at DD
 have E:spinCh*ᵥv=(((-1:ℝ):ℂ)) • v:=by simpa using e
 rw [actual_weight_square p ((k:ℝ)+1/2) (-1) h q D DD v E]
 have T:=actual_spin_minus_eigen p k n h q
 rw [show -( -1:ℝ)=1 by norm_num]
 have T':spinFirst 1 (p:ℝ) ((k:ℝ)+1/2) (spinFirst (-1) (p:ℝ) ((k:ℝ)+1/2) (spinMinusMode p k n)) u=
   -spinSq p (j (p-1) k n)*spinMinusMode p k n u:=by linarith
 rw [T']
 unfold modeData spinSq
 push_cast
 simp only [smul_smul]
 module
#print axioms actual_ang_data
#print axioms actual_mode_data_derivative
#print axioms actual_ang_data_derivative
#print axioms actual_combined_mass_mode
end AdS5CFT4.SUSY.IIBSpin.HooftSpin

import AdS5CFT4.Perturbative.TimelikeAllSpinSpectrum
import AdS5CFT4.Perturbative.QSCHahnPhysical
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Actual all-spin LO timelike Mellin evolution in the measured
three-species basis. A genuine componentwise derivative solves
the three-channel evolution matrix equation. The normalization
a=λ/(4π²)=4g², cut prefactor a/2 and the μ² RG-to-dimension
factor −2 are explicit conventional physical inputs for the
comparison to the independent even-spin two-site Baxter result.
No finite-coupling timelike/spacelike reciprocity is asserted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TimelikeAll
open Real Matrix Finset
open AdS5CFT4.Perturbative.TwistTwo (H)

def modeRate(a:ℝ)(n:ℕ)(j:Fin 3):ℝ:=a/2*harmonicEigen n j
def generator(a:ℝ)(n:ℕ):Matrix (Fin 3) (Fin 3) ℝ:=(a/2) • momentMatrix n

theorem actual_generator_modes(a:ℝ)(n:ℕ):
    generator a n*eigenbasis n=eigenbasis n*Matrix.diagonal (modeRate a n):=by
  unfold generator modeRate
  rw [Matrix.smul_mul,actual_diagonalization,←Matrix.mul_smul]
  congr 1
  ext i j
  by_cases h:i=j
  · subst j;simp [Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul]
  · simp [Matrix.diagonal_apply,Matrix.smul_apply,h]

def modeAmplitude(a:ℝ)(n:ℕ)(c:Fin 3→ℝ)(t:ℝ)(j:Fin 3):ℝ:=
  c j*exp (modeRate a n j*t)
def flow(a:ℝ)(n:ℕ)(c:Fin 3→ℝ)(t:ℝ):Fin 3→ℝ:=
  (eigenbasis n).mulVec (modeAmplitude a n c t)

theorem mode_derivative(a:ℝ)(n:ℕ)(c:Fin 3→ℝ)(t:ℝ)(j:Fin 3):
    HasDerivAt (fun z=>modeAmplitude a n c z j)
      (modeRate a n j*modeAmplitude a n c t j) t:=by
  unfold modeAmplitude
  convert (((hasDerivAt_id t).const_mul (modeRate a n j)).exp).const_mul (c j) using 1
  simp [id]
  ring_nf
  simp [id]

theorem flow_initial(a:ℝ)(n:ℕ)(c:Fin 3→ℝ):flow a n c 0=(eigenbasis n).mulVec c:=by
  unfold flow modeAmplitude
  simp

theorem actual_rate_density(a:ℝ)(n:ℕ)(c:Fin 3→ℝ)(t:ℝ):
    (generator a n).mulVec (flow a n c t)=
      (eigenbasis n).mulVec (fun j=>modeRate a n j*modeAmplitude a n c t j):=by
  rw [flow,Matrix.mulVec_mulVec,actual_generator_modes,←Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem actual_flow_equation(a:ℝ)(n:ℕ)(c:Fin 3→ℝ)(t:ℝ)(i:Fin 3):
    HasDerivAt (fun z=>flow a n c z i)
      ((generator a n).mulVec (flow a n c t) i) t:=by
  rw [actual_rate_density]
  convert HasDerivAt.sum (u:=univ) (fun j _=>
    (mode_derivative a n c t j).const_mul ((eigenbasis n) i j)) using 1
  · funext z
    simp [flow,Matrix.mulVec,dotProduct,Finset.sum_apply]
  · rfl

theorem mode_index(n:ℕ)(j:Fin 3):harmonicEigen n j= -2*H (n+2*j.val):=by
  fin_cases j <;>norm_num [harmonicEigen]

theorem full_energy_conservation(a:ℝ):
    (generator a 0).mulVec (fun _=>1:Fin 3→ℝ)=0:=by
  funext i
  have H:=congrFun (energy_eigenvector 0) i
  unfold generator
  simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,H]
  simp [AdS5CFT4.Perturbative.TwistTwo.H]

open AdS5CFT4.Perturbative.QSC.Hahn Complex in
theorem actual_mode_Baxter(m:ℕ)(j:Fin 3)(g:ℝ):
    ((-2*modeRate (4*g^2) (2*m) j:ℝ):ℂ)=
      2*I*(g:ℂ)^2*
        (qPrime (2*(m+j.val)) (I/2)/q (2*(m+j.val)) (I/2)-
          qPrime (2*(m+j.val)) (-I/2)/q (2*(m+j.val)) (-I/2)):=by
  rw [exact_gamma (m+j.val)]
  unfold modeRate
  rw [mode_index,show 2*m+2*j.val=2*(m+j.val) by omega,←actual_gauge_harmonic]
  push_cast
  ring

end AdS5CFT4.Perturbative.TimelikeAll
#print axioms AdS5CFT4.Perturbative.TimelikeAll.actual_flow_equation
#print axioms AdS5CFT4.Perturbative.TimelikeAll.actual_mode_Baxter

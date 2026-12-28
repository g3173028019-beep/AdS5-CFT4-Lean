import AdS5CFT4.Perturbative.GKPLameEuclideanFloquet
import AdS5CFT4.Perturbative.GKPLamePhysicalModes

/-! True all-frequency physical transverse Euclidean operator on the
folded 2π worldsheet, and its independent period transfer determinant.
Source periodic determinant prescription of arXiv:1001.4018 is used
only at the final interpretation; the differential equation, independent
basis and finite monodromy are proved here from the genuine geometry. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Matrix

def euSpectral(p:Modulus)(Ω:ℝ):ℝ:= -(Ω/omega p)^2
def euPhysicalWave(p:Modulus)(Ω:ℝ)(s:Bool):ℝ→ℝ:=
    spatialWave p (euWave p (euSpectral p Ω) (if s then euRate p (euSpectral p Ω) else -euRate p (euSpectral p Ω)))

theorem euSpectral_nonpos(p:Modulus)(Ω:ℝ):euSpectral p Ω≤0:=neg_nonpos.mpr (sq_nonneg _)

theorem euPhysical_equation(p:Modulus)(Ω:ℝ)(s:Bool)(σ:ℝ):
    physicalOp p (euPhysicalWave p Ω s) σ+Ω^2*euPhysicalWave p Ω s σ=0:=by
  let e:=euSpectral p Ω
  let a:=if s then euRate p e else -euRate p e
  have E:e≤0:=euSpectral_nonpos p Ω
  have A:a^2=euCubic p e:=by cases s <;>simp [a,euRate_sq p E]
  have H:=actual_mode_transport p (fun x=>(euWave_jet p E a x).differentiableAt)
    (fun x=>(euWave_second p E a A x).differentiableAt) e
    (fun x=>euWave_lame p E s x) σ
  change physicalOp p (euPhysicalWave p Ω s) σ=omega p^2*e*euPhysicalWave p Ω s σ at H
  rw [H]
  have Z:omega p^2*e= -Ω^2:=by unfold e euSpectral;field_simp [(omega_pos p).ne']
  rw [Z]
  ring

def euPhysicalBasis(p:Modulus)(Ω σ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    !![euPhysicalWave p Ω true σ,euPhysicalWave p Ω false σ;
      deriv (euPhysicalWave p Ω true) σ,deriv (euPhysicalWave p Ω false) σ]
def velocityScale(p:Modulus):Matrix (Fin 2) (Fin 2) ℝ:=!![1,0;0,omega p]
def physicalTransfer(p:Modulus)(Ω:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    euPhysicalBasis p Ω (2*π)*(euPhysicalBasis p Ω 0)⁻¹

theorem actual_scaled_basis(p:Modulus)(Ω σ:ℝ):
    euPhysicalBasis p Ω σ=velocityScale p*euBasis p (euSpectral p Ω) (omega p*σ):=by
  let e:=euSpectral p Ω
  have E:e≤0:=euSpectral_nonpos p Ω
  have J(a:ℝ):deriv (spatialWave p (euWave p e a)) σ=
      omega p*deriv (euWave p e a) (omega p*σ):=congrFun (derivative_scaled p (fun x=>(euWave_jet p E a x).differentiableAt)) σ
  ext i j
  fin_cases i <;> fin_cases j <;>simp [euPhysicalBasis,euPhysicalWave,velocityScale,euBasis,Matrix.mul_apply,Fin.sum_univ_two,e,spatialWave,J]

theorem actual_physical_basis_det(p:Modulus)(Ω σ:ℝ):
    (euPhysicalBasis p Ω σ).det=omega p*(-2*euRate p (euSpectral p Ω)):=by
  rw [actual_scaled_basis,Matrix.det_mul,euBasis_det p (euSpectral_nonpos p Ω)]
  simp [velocityScale,Matrix.det_fin_two]

theorem actual_physical_period(p:Modulus)(Ω:ℝ):
    euPhysicalBasis p Ω (2*π)=euPhysicalBasis p Ω 0*euDiagonal p (euSpectral p Ω):=by
  rw [actual_scaled_basis,actual_scaled_basis]
  have H:omega p*(2*π)=euFullPeriod p:=by unfold omega euFullPeriod;field_simp [pi_pos.ne'] <;>ring
  rw [H,euBasis_period p (euSpectral_nonpos p Ω),mul_assoc,mul_zero]

theorem actual_physical_trace(p:Modulus)(Ω:ℝ):
    Matrix.trace (physicalTransfer p Ω)=2*Real.cosh (euPeriodAction p (euSpectral p Ω)):=by
  have D:IsUnit (euPhysicalBasis p Ω 0).det:=isUnit_iff_ne_zero.mpr (by
    rw [actual_physical_basis_det]
    exact mul_ne_zero (omega_pos p).ne' (by linarith [euRate_pos p (euSpectral_nonpos p Ω)]))
  unfold physicalTransfer
  rw [actual_physical_period,Matrix.trace_mul_comm,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ D,one_mul]
  unfold euDiagonal Matrix.trace
  simp [Fin.sum_univ_two,Real.cosh_eq]
  ring

theorem actual_physical_periodic_readout(p:Modulus)(Ω:ℝ):
    Matrix.trace (physicalTransfer p Ω)-2=4*Real.sinh (euPeriodAction p (euSpectral p Ω)/2)^2 ∧
    0<Matrix.trace (physicalTransfer p Ω)-2:=by
  rw [actual_physical_trace]
  have H:=Real.cosh_two_mul (euPeriodAction p (euSpectral p Ω)/2)
  rw [show 2*(euPeriodAction p (euSpectral p Ω)/2)=euPeriodAction p (euSpectral p Ω) by ring] at H
  have J:=Real.cosh_sq_sub_sinh_sq (euPeriodAction p (euSpectral p Ω)/2)
  have A:2*Real.cosh (euPeriodAction p (euSpectral p Ω))-2=4*Real.sinh (euPeriodAction p (euSpectral p Ω)/2)^2:=by
    linarith [H,J]
  rw [A]
  exact ⟨rfl,mul_pos (by norm_num) (sq_pos_of_pos (Real.sinh_pos_iff.mpr (by linarith [euPeriodAction_pos p (euSpectral_nonpos p Ω)])))⟩

#print axioms euPhysical_equation
#print axioms actual_physical_trace
#print axioms actual_physical_periodic_readout
end AdS5CFT4.Perturbative.GKP.Lame

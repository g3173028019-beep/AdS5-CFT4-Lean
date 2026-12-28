import AdS5CFT4.Protected.HKLLPoincarePlane
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The Lorentzian scalar Laplace–Beltrami operator is evaluated
in the actual diagonal Poincare metric. The true KG radial
equation of the compact analytic smearing matches this
covariant divergence, including the time sign and determinant. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex Matrix Set Filter
open scoped Topology
open scoped BigOperators
def lorSign(i:Fin 5):ℝ:=if i=0 then -1 else 1
def lorMetric(L z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (fun i=>lorSign i*(L/z)^2)
def invMetric(L z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (fun i=>lorSign i*(z/L)^2)
lemma inverse_actual(L z:ℝ)(hL:0<L)(hz:0<z):lorMetric L z*invMetric L z=1:=by
  rw [lorMetric,invMetric,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases E:i=j
  · subst j
    simp [lorSign,Matrix.one_apply]
    split <;> field_simp [hL.ne',hz.ne']
  · simp [E,Matrix.one_apply]
lemma determinant_actual(L z:ℝ):(lorMetric L z).det=-(L/z)^10:=by
  rw [lorMetric,Matrix.det_diagonal]
  norm_num [lorSign,Fin.prod_univ_succ]
  ring
def fullDensity(L z:ℝ):ℝ:=Real.sqrt (-(lorMetric L z).det)
lemma density_actual(L z:ℝ)(hL:0<L)(hz:0<z):fullDensity L z=(L/z)^5:=by
  rw [fullDensity,determinant_actual,neg_neg,show (L/z)^10=((L/z)^5)^2 by ring,Real.sqrt_sq (by positivity)]
lemma flux_coeff(L z:ℝ)(hL:0<L)(hz:0<z)(i:Fin 5):
    fullDensity L z*invMetric L z i i=lorSign i*(L/z)^3:=by
  rw [density_actual L z hL hz,invMetric,Matrix.diagonal_apply_eq]
  field_simp [hL.ne',hz.ne']
lemma flux_jet(L z:ℝ)(hz:0<z):
    HasDerivAt (fun z:ℝ=>(((L/z)^3:ℝ):ℂ)) ((-3*L^3/z^4:ℝ):ℂ) z:=by
  have H:HasDerivAt (fun z:ℝ=>L/z) (-L/z^2) z:=by
    convert (hasDerivAt_const z L).div (hasDerivAt_id z) hz.ne' using 1 <;> first | rfl | simp
  convert (H.pow 3).ofReal_comp using 1
  field_simp [hz.ne'];ring
def physicalFlux(L d:ℝ)(v:V4)(z:ℝ):ℂ:=
    (fullDensity L z*invMetric L z 4 4:ℝ)*deriv (smear d v) z
lemma radialCovariant(L d:ℝ)(hL:0<L)(hd:3<d)(v:V4)(z:ℝ)(hz:0<z):
    deriv (physicalFlux L d v) z/(fullDensity L z:ℂ)=
      ((z:ℂ)^2*deriv (deriv (smear d v)) z-3*(z:ℂ)*deriv (smear d v) z)/(L:ℂ)^2:=by
  have E:physicalFlux L d v=ᶠ[𝓝 z] fun y=>(((L/y)^3:ℝ):ℂ)*smearPrime d v y:=by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    unfold physicalFlux
    rw [flux_coeff L y hL hy,(smear_jet d hd v y hy).deriv]
    norm_num [lorSign]
  have J:=((flux_jet L z hz).mul (smear_second_jet d hd v z hz)).deriv
  change deriv (fun y:ℝ=>(((L/y)^3:ℝ):ℂ)*smearPrime d v y) z=_ at J
  rw [E.deriv_eq,J,
      density_actual L z hL hz,(smear_jet d hd v z hz).deriv,actual_second d hd v z hz]
  push_cast
  have A:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
  have B:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  field_simp [A,B]
  ring
def boundaryPhase(k x:ℝ):ℂ:=Complex.exp (Complex.I*(k:ℂ)*(x:ℂ))
lemma phase_first(k x:ℝ):HasDerivAt (boundaryPhase k) (Complex.I*(k:ℂ)*boundaryPhase k x) x:=by
  have H:=(((hasDerivAt_id' x).ofReal_comp).const_mul (Complex.I*(k:ℂ))).cexp
  convert H using 1
  · rfl
  · unfold boundaryPhase;norm_num;ring
lemma phase_second(k x:ℝ):deriv (deriv (boundaryPhase k)) x=-(k:ℂ)^2*boundaryPhase k x:=by
  have E:deriv (boundaryPhase k)=fun y=>Complex.I*(k:ℂ)*boundaryPhase k y:=funext fun y=>(phase_first k y).deriv
  rw [E,((phase_first k x).const_mul (Complex.I*(k:ℂ))).deriv]
  linear_combination (k:ℂ)^2*boundaryPhase k x*Complex.I_mul_I
/-- For the picked Fourier channel the four boundary derivatives
are the independent, actual exponential second derivatives. The
radial density term is evaluated on the original metric. -/
theorem physical_mode_KG(L d ω p₁ p₂ p₃ z:ℝ)(hL:0<L)(hd:3<d)(hz:0<z):
    let v:=plane ω p₁ p₂ p₃
    deriv (physicalFlux L d v) z/(fullDensity L z:ℂ)+
      ((invMetric L z 0 0:ℝ)*deriv (deriv (boundaryPhase (-ω))) 0+
       (invMetric L z 1 1:ℝ)*deriv (deriv (boundaryPhase p₁)) 0+
       (invMetric L z 2 2:ℝ)*deriv (deriv (boundaryPhase p₂)) 0+
       (invMetric L z 3 3:ℝ)*deriv (deriv (boundaryPhase p₃)) 0)*smear d v z-
       ((d:ℂ)*((d:ℂ)-4)/(L:ℂ)^2)*smear d v z=0:=by
  dsimp only
  rw [radialCovariant L d hL hd _ z hz]
  simp only [phase_second,boundaryPhase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  simp [invMetric,lorSign]
  have H:=actual_radial_KG d hd ω p₁ p₂ p₃ z hz
  dsimp only at H
  unfold qSquare at H
  push_cast at H ⊢
  have B:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  field_simp [B]
  linear_combination H
#print axioms inverse_actual
#print axioms determinant_actual
#print axioms radialCovariant
#print axioms physical_mode_KG
end AdS5CFT4.Protected.HKLL

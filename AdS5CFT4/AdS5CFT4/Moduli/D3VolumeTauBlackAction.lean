import AdS5CFT4.Moduli.D3VolumeTauEquations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! The original static planar five-dimensional Einstein-frame scalar
sector with breathing and τ. Use the actual exterior black metric
g = diag(-e²ᴬ f,e²ᴬ,e²ᴬ,e²ᴬ,1/f), f>0, the inverse and determinant,
and the literal canonical kinetic/potential density. This verifies
the scalar EL rows of this selected five-dimensional physical
action; extending the previously checked ten-dimensional radial
reduction to an arbitrary black ten-dimensional metric is separate.
-/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Matrix Real Finset
open scoped BigOperators
def blackMetric (A f:ℝ):AdS5CFT4.Moduli.Metric5:=
    diagonal (fun i:Fin 5=>if i=4 then f⁻¹ else if i=0 then -exp (2*A)*f else exp (2*A))
def blackInverse (A f:ℝ):AdS5CFT4.Moduli.Metric5:=
    diagonal (fun i:Fin 5=>if i=4 then f else if i=0 then (-exp (2*A)*f)⁻¹ else (exp (2*A))⁻¹)
theorem actual_black_inverse (A:ℝ){f:ℝ}(f0:f≠0):
    blackMetric A f*blackInverse A f=1:=by
  unfold blackMetric blackInverse
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    simp only [diagonal_apply,if_true,Matrix.one_apply_eq]
    split_ifs <;>simp [f0,(exp_pos (2*A)).ne']
    all_goals field_simp [f0,(exp_pos (2*A)).ne']
  · simp [diagonal_apply,Matrix.one_apply,h]
theorem actual_black_det (A:ℝ){f:ℝ}(f0:f≠0):
    (blackMetric A f).det= -exp (8*A):=by
  unfold blackMetric
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have H:exp (8*A)=exp (2*A)^4:=by rw [←exp_natCast_mul];push_cast;ring_nf
  rw [H]
  field_simp [f0] <;>ring
theorem actual_black_density (A:ℝ){f:ℝ}(f0:f≠0):
    sqrt |(blackMetric A f).det|=exp (4*A):=by
  rw [actual_black_det A f0,abs_neg,abs_of_pos (exp_pos _)]
  apply (sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le).mpr
  rw [←exp_natCast_mul];push_cast;ring_nf
def radialCov (p q:ℝ):AdS5CFT4.Moduli.Metric5:=
    diagonal (fun i:Fin 5=>if i=4 then p*q else 0)
def blackDot (A f p q:ℝ):ℝ:=trace (blackInverse A f*radialCov p q)
theorem actual_radial_dot (A f p q:ℝ):blackDot A f p q=f*p*q:=by
  unfold blackDot blackInverse radialCov
  rw [diagonal_mul_diagonal]
  norm_num [trace,Fin.sum_univ_succ];ring
/-- Negative Lorentzian scalar density. The scalar coefficient
40/3 and fixed F5 potential are those independently computed
from the actual ten-dimensional breathing ansatz. -/
def staticScalarDensity (L A f U u φ p q:ℝ):ℝ:=
  -sqrt |(blackMetric A f).det| *
    (40/3*blackDot A f u u+(blackDot A f p p+exp (2*φ)*blackDot A f q q)/2+
      volumePotential L U)
def staticWeight (A f:ℝ):ℝ:=exp (4*A)*f
theorem literal_static_density (L A U u φ p q:ℝ){f:ℝ}(f0:f≠0):
    staticScalarDensity L A f U u φ p q=
      -(staticWeight A f)*(40/3*u^2+(p^2+exp (2*φ)*q^2)/2)-
      exp (4*A)*volumePotential L U:=by
  unfold staticScalarDensity staticWeight
  rw [actual_black_density A f0]
  simp_rw [actual_radial_dot]
  ring
theorem actual_U_partial (L A U u φ p q:ℝ){f:ℝ}(f0:f≠0):
    HasDerivAt (fun z=>staticScalarDensity L A f z u φ p q)
      (-(80/3)*exp (4*A)*scalarForce L U) U:=by
  simp_rw [literal_static_density _ _ _ _ _ _ _ f0]
  apply (((potential_jet L U).const_mul (exp (4*A))).const_sub
    (-(staticWeight A f)*(40/3*u^2+(p^2+exp (2*φ)*q^2)/2))).congr_deriv
  ring
theorem actual_u_partial (L A U u φ p q:ℝ){f:ℝ}(f0:f≠0):
    HasDerivAt (fun z=>staticScalarDensity L A f U z φ p q)
      (-(80/3)*staticWeight A f*u) u:=by
  simp_rw [literal_static_density _ _ _ _ _ _ _ f0]
  apply (((((hasDerivAt_pow 2 u).const_mul (40/3)).add_const
    ((p^2+exp (2*φ)*q^2)/2)).const_mul (-(staticWeight A f))).sub_const
      (exp (4*A)*volumePotential L U)).congr_deriv
  ring
theorem actual_phi_partial (L A U u φ p q:ℝ){f:ℝ}(f0:f≠0):
    HasDerivAt (fun z=>staticScalarDensity L A f U u z p q)
      (-staticWeight A f*exp (2*φ)*q^2) φ:=by
  simp_rw [literal_static_density _ _ _ _ _ _ _ f0]
  apply ((((((((hasDerivAt_id φ).const_mul 2).exp.mul_const (q^2)).const_add (p^2)).div_const 2).const_add
    (40/3*u^2)).const_mul (-staticWeight A f)).sub_const
      (exp (4*A)*volumePotential L U)).congr_deriv
  simp only [id_eq]
  ring
theorem actual_p_partial (L A U u φ p q:ℝ){f:ℝ}(f0:f≠0):
    HasDerivAt (fun z=>staticScalarDensity L A f U u φ z q)
      (-staticWeight A f*p) p:=by
  simp_rw [literal_static_density _ _ _ _ _ _ _ f0]
  apply ((((((hasDerivAt_pow 2 p).add_const (exp (2*φ)*q^2)).div_const 2).const_add
    (40/3*u^2)).const_mul (-staticWeight A f)).sub_const
      (exp (4*A)*volumePotential L U)).congr_deriv
  ring
theorem actual_q_partial (L A U u φ p q:ℝ){f:ℝ}(f0:f≠0):
    HasDerivAt (fun z=>staticScalarDensity L A f U u φ p z)
      (-staticWeight A f*exp (2*φ)*q) q:=by
  simp_rw [literal_static_density _ _ _ _ _ _ _ f0]
  apply (((((((hasDerivAt_pow 2 q).const_mul (exp (2*φ))).const_add (p^2)).div_const 2).const_add
    (40/3*u^2)).const_mul (-staticWeight A f)).sub_const
      (exp (4*A)*volumePotential L U)).congr_deriv
  ring
#print axioms actual_black_inverse
#print axioms actual_black_density
#print axioms literal_static_density
#print axioms actual_U_partial
#print axioms actual_phi_partial
#print axioms actual_q_partial
end AdS5CFT4.Moduli.VolumeWarp

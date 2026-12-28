import AdS5CFT4.Localization.GiantOrientationD3Limit
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! The level is checked by the actual projective line curvature
integral on its full affine coordinate plane. The omitted point at
infinity has zero area, so the supplied smooth projective extension
has first Chern number N. This fixes the factor of 2π independently
from the algebraic color normalization. -/
noncomputable section
open Real Complex MeasureTheory Filter Set
open scoped Topology Classical ComplexConjugate
namespace AdS5CFT4.Localization.GiantOrientation
def curveForm(N:ℕ)(z:ℂ):ℝ:=curvature N (z,0) (1,0) (I,0)
lemma CP1_point(N:ℕ)(z:ℂ):
    curveForm N z=2*N/(1+normSq z)^2:=by
  rw [curveForm,measured_curvature]
  have E:0<1+normSq z:=by linarith [normSq_nonneg z]
  unfold kahler H norm2
  simp [Complex.sub_im,Complex.div_im,Complex.normSq_ofReal,Complex.normSq_mul,Complex.mul_im,Complex.mul_re,pow_two,Complex.normSq_apply]
  field_simp [show 1+z.re*z.re+z.im*z.im≠0 by nlinarith]
  <;> ring
def primitive(r:ℝ):ℝ:=-(1+r^2)⁻¹
def radial(r:ℝ):ℝ:=2*r/(1+r^2)^2
lemma radial_jet(r:ℝ):HasDerivAt primitive (radial r) r:=by
  have G:1+r^2≠0:=by positivity
  have H:=((hasDerivAt_id r).pow 2).const_add 1
  convert (H.inv G).neg using 1
  · rfl
  · simp [radial];ring
lemma integral_radial:(∫r in Ioi (0:ℝ),radial r)=1:=by
  have T:Tendsto primitive atTop (𝓝 0):=by
    unfold primitive
    have U:Tendsto (fun r:ℝ↦1+r^2) atTop atTop:=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide:2≠0))
    simpa using (tendsto_inv_atTop_zero.comp U).neg
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ))
    (fun x _↦radial_jet x) (fun x hx↦by unfold radial;exact div_nonneg (mul_nonneg (by norm_num) hx.out.le) (sq_nonneg _)) T
  simpa [primitive] using H
/-- Full actual Lebesgue integral of the pulled CP1 curvature
in a single affine patch; normalization is not fitted from N. -/
theorem projective_flux(N:ℕ):(∫z:ℂ,curveForm N z)=2*π*N:=by
  rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g:=fun p:ℝ×ℝ↦radial p.1*(N:ℝ)) (by
      intro p hp
      dsimp only
      rw [CP1_point]
      rw [←Complex.sq_norm,Complex.norm_polarCoord_symm,abs_of_pos hp.1.out]
      unfold radial
      simp [smul_eq_mul]
      ring)]
  rw [Measure.volume_eq_prod,setIntegral_prod_mul radial (fun _↦(N:ℝ)),integral_radial]
  simp [Real.volume_real_Ioo_of_le (by linarith [pi_pos]: -π≤π)]
  ring <;> simp
#print axioms projective_flux
end AdS5CFT4.Localization.GiantOrientation

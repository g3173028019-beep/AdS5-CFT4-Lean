import AdS5CFT4.Moduli.LLMDiskPolar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! A genuinely non-axisymmetric, area-preserving linear image of
the LLM plane's black disk. Compute its real-plane measured moments
without assuming a quantum droplet or treating a nonround region as
a radial profile. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ellipse
open Set MeasureTheory Real Matrix
open scoped Matrix BigOperators

def squeeze(k:ℝ)(z:ℂ):ℂ:=⟨k*z.re,k⁻¹*z.im⟩
theorem squeeze_cont(k:ℝ):Continuous (squeeze k):=by
  have E:squeeze k=fun z:ℂ=>(((k*z.re):ℝ):ℂ)+(((k⁻¹*z.im):ℝ):ℂ)*Complex.I:=by
    funext z;apply Complex.ext <;>simp [squeeze,Complex.mul_re,Complex.mul_im]
  rw [E]
  fun_prop

def squeezeEquiv {k:ℝ}(np:k≠0):ℂ≃ᵐℂ where
  toFun:=squeeze k
  invFun:=squeeze k⁻¹
  left_inv z:=by apply Complex.ext <;> simp [squeeze,np,←mul_assoc]
  right_inv z:=by apply Complex.ext <;> simp [squeeze,np,←mul_assoc]
  measurable_toFun:=(squeeze_cont k).measurable
  measurable_invFun:=(squeeze_cont k⁻¹).measurable

def matrix(k:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=Matrix.diagonal ![k,k⁻¹]

theorem det_one {k:ℝ}(np:k≠0):(matrix k).det=1:=by
  rw [matrix,Matrix.det_diagonal,Fin.prod_univ_two]
  simp [np]

theorem squeeze_actual_linear(k:ℝ)(z:ℂ):
    squeeze k z=Complex.measurableEquivPi.symm ((matrix k).mulVecLin (Complex.measurableEquivPi z)):=by
  apply Complex.ext <;>
    simp [squeeze,matrix,Matrix.mulVecLin,Matrix.mulVec,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]

theorem measure_preserving {k:ℝ}(np:k≠0):MeasurePreserving (squeeze k):=by
  have M:MeasurePreserving ((matrix k).mulVecLin):=by
    refine ⟨(matrix k).mulVecLin.continuous_of_finiteDimensional.measurable,?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [det_one np];norm_num)]
    simp [det_one np]
  have H:=Complex.volume_preserving_equiv_pi.symm.comp (M.comp Complex.volume_preserving_equiv_pi)
  convert H using 1
  exact funext (squeeze_actual_linear k)

def blackEllipse(k R:ℝ):Set ℂ:=squeeze k '' Metric.ball 0 R

theorem ellipse_readout {k:ℝ}(np:k≠0)(R:ℝ)(f:ℂ→ℝ):
    (∫z in blackEllipse k R,f z)=∫z in Metric.ball (0:ℂ) R,f (squeeze k z):=
  (measure_preserving np).setIntegral_image_emb (squeezeEquiv np).measurableEmbedding f _

#print axioms det_one
#print axioms measure_preserving
#print axioms ellipse_readout
end AdS5CFT4.Moduli.LLM.Ellipse

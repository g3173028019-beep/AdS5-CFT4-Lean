import AdS5CFT4.SUSY.RadialDuhamelDifference
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Actual noncommuting exponential derivative along any
differentiable finite-dimensional measured transfer path.
The finite-difference identity gives an exact slope; the
integrated kernel is jointly continuous by genuine compact
parameter integration. No gap, differentiable eigenvectors
or termwise power-series differentiation is needed. -/
noncomputable section
open NormedSpace MeasureTheory intervalIntegral Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.RadialDuhamel
variable {A:Type*}[NormedRing A][NormedAlgebra ℝ A][NormedAlgebra ℚ A][CompleteSpace A]

lemma insert_smul(r:ℝ)(X Y Z:A):insert X (r • Y) Z=r • insert X Y Z:=by
  unfold insert kernel
  simp_rw [mul_smul_comm,smul_mul_assoc]
  rw [intervalIntegral.integral_smul]

lemma actual_exponential_slope(P:ℝ→A)(t₀ t:ℝ):
    slope (fun t=>exp (P t)) t₀ t=insert (P t) (slope P t₀ t) (P t₀):=by
  rw [slope_def_module,slope_def_module,actual_exponential_difference,insert_smul]

variable [LocallyCompactSpace A]

lemma insert_joint_continuous:Continuous (fun p:A×A×A=>insert p.1 p.2.1 p.2.2):=by
  let f:=fun (p:A×A×A) (s:ℝ)=>kernel p.1 p.2.1 p.2.2 s
  have D:Continuous (Function.uncurry f):=by
    unfold f Function.uncurry kernel
    fun_prop
  have J:=continuous_parametric_integral_of_continuous (μ:=volume) D
    (isCompact_Icc :IsCompact (Icc (0:ℝ) 1))
  have E:(fun p:A×A×A=>insert p.1 p.2.1 p.2.2)=
      (fun p:A×A×A=>∫s in Icc (0:ℝ) 1,f p s ∂volume):=by
    funext p
    unfold insert f
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  rw [E]
  exact J

theorem actual_exponential_path_derivative(P:ℝ→A)(t₀:ℝ)(Y:A)(D:HasDerivAt P Y t₀):
    HasDerivAt (fun t=>exp (P t)) (insert (P t₀) Y (P t₀)) t₀:=by
  have Q:Tendsto (fun t=>P t) (𝓝[≠] t₀) (𝓝 (P t₀)):=D.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T:Tendsto (fun t=>(P t,slope P t₀ t,P t₀)) (𝓝[≠] t₀) (𝓝 (P t₀,Y,P t₀)):=
    Q.prodMk_nhds (D.tendsto_slope.prodMk_nhds tendsto_const_nhds)
  have J:=insert_joint_continuous.continuousAt.tendsto.comp T
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply J.congr
  intro t
  exact (actual_exponential_slope P t₀ t).symm

#print axioms insert_joint_continuous
#print axioms actual_exponential_path_derivative
end AdS5CFT4.SUSY.RadialDuhamel

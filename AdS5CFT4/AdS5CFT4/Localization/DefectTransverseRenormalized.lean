import AdS5CFT4.Localization.DefectTransverseDimReg
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Actual finite renormalized coefficient of the scalar ladder two-point
after the crossed-rung domain computation. Source 2202.00028 App.E
relative color/diagram and coupling counterterm are separate inputs;
the dimensional-regulator limit is an ordinary differentiability
calculation on the actual real functions. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.DefectTransverseDimReg

def b(e L τ:ℝ):ℝ:=exp (log (L-τ)*e)+2*exp (log τ*e)-exp (log (L+τ)*e)
def numerator(e L τ μ:ℝ):ℝ:=1-exp (log μ*e)*b e L τ/(2*(1-e))
def subtracted(e L τ μ:ℝ):ℝ:=exp (log (μ*τ)*e)*(numerator e L τ μ/e)
def finite(L τ μ:ℝ):ℝ:=-(1+log μ+log τ+(log (L-τ)-log (L+τ))/2)

theorem exp_slope (c:ℝ):HasDerivAt (fun e:ℝ↦exp (c*e)) c 0:=by
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul c).exp)

theorem bracket_derivative (L τ:ℝ):
    HasDerivAt (fun e↦b e L τ) (log (L-τ)+2*log τ-log (L+τ)) 0:=
  ((exp_slope (log (L-τ))).add ((exp_slope (log τ)).const_mul 2)).sub (exp_slope (log (L+τ)))

theorem numerator_derivative (L τ μ:ℝ):
    HasDerivAt (fun e↦numerator e L τ μ) (finite L τ μ) 0:=by
  have B:=bracket_derivative L τ
  have D:HasDerivAt (fun e:ℝ↦2*(1-e)) (-2) 0:=
    by simpa using (((hasDerivAt_id (0:ℝ)).const_sub 1).const_mul 2)
  have H:=(((exp_slope (log μ)).fun_mul B).fun_div D (by norm_num)).const_sub 1
  convert H using 1
  · rfl
  · simp [b,finite]
    ring

theorem actual_DR_limit (L τ μ:ℝ):
    Tendsto (fun e↦subtracted e L τ μ) (𝓝[>] 0) (𝓝 (finite L τ μ)):=by
  have H:∀e:ℝ,numerator e L τ μ/e=e⁻¹*(numerator e L τ μ-numerator 0 L τ μ):=by
    intro e
    simp [numerator,b,div_eq_mul_inv,mul_comm]
  unfold subtracted
  simp_rw [H]
  have D: Tendsto (fun e:ℝ↦e⁻¹*(numerator e L τ μ-numerator 0 L τ μ)) (𝓝[>] 0) (𝓝 (finite L τ μ)):=by
    simpa only [zero_add,smul_eq_mul] using (numerator_derivative L τ μ).tendsto_slope_zero_right
  have T: Tendsto (fun e:ℝ↦exp (log (μ*τ)*e)) (𝓝[>] 0) (𝓝 1):=by
    simpa using ((exp_slope (log (μ*τ))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  simpa only [one_mul] using T.mul D

theorem literal_subtraction {e L τ μ:ℝ}(E:0<e)(E1:e<1)(T:0<τ)(L0:τ<L)(M:0<μ):
    (μ*τ)^e*(1/e-μ^e*(leftRung e L τ+rightRung e L τ)/2)=subtracted e L τ μ:=by
  rw [crossed_ladders E E1 T L0]
  unfold subtracted numerator b
  simp only [Real.rpow_def_of_pos (mul_pos M T),Real.rpow_def_of_pos M,
    Real.rpow_def_of_pos (sub_pos.mpr L0),Real.rpow_def_of_pos T,Real.rpow_def_of_pos (show 0<L+τ by linarith)]
  field_simp [E.ne',(show 1-e≠0 by linarith)] <;>ring

theorem original_subtracted_limit {L τ μ:ℝ}(T:0<τ)(L0:τ<L)(M:0<μ):
    Tendsto (fun e:ℝ↦(μ*τ)^e*(1/e-μ^e*(leftRung e L τ+rightRung e L τ)/2))
      (𝓝[>] 0) (𝓝 (finite L τ μ)):=by
  apply (actual_DR_limit L τ μ).congr'
  have A: (Ioo (0:ℝ) 1) ∈ 𝓝[>] (0:ℝ):=Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [A] with e J
  exact (literal_subtraction J.1 J.2 T L0 M).symm

#print axioms original_subtracted_limit
end AdS5CFT4.Localization.DefectTransverseDimReg

import AdS5CFT4.Perturbative.QSCParameterCircle
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A genuinely analytic remainder after a vanishing
order has a parameter-continuous zero value, obtained
from a fixed contour of the original source, without
assuming the Taylor coefficient itself is continuous. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Complex Set Filter Metric
open scoped Topology

variable {E:Type*} [PseudoMetricSpace E]

theorem cauchy_divided_center (F G:ℂ→ℂ)(n:ℕ)(R:ℝ)(R0:0<R)
    (H:DifferentiableOn ℂ G (closedBall 0 R))(J:∀w,F w=w^n*G w):
    (∮ w in C(0,R),F w/w^(n+1))=(2*(Real.pi:ℂ)*I)*G 0:=by
  have A:=H.circleIntegral_sub_inv_smul (by simpa using R0 : (0:ℂ)∈ball 0 R)
  rw [smul_eq_mul] at A
  rw [←A]
  apply circleIntegral.integral_congr R0.le
  intro w W
  have N:w≠0:=by
    intro N
    have Q:0=R:=by simpa [N,mem_sphere] using W
    linarith
  change F w/w^(n+1)=(w-0)⁻¹ • G w
  rw [J,pow_succ,sub_zero,smul_eq_mul]
  field_simp [N]

theorem cauchy_center_param {K:Set E}(hK:IsCompact K)
    (F G:E→ℂ→ℂ)(n:ℕ)(R:ℝ)(R0:0<R)
    (HF:ContinuousOn (fun p:E × ℂ => F p.1 p.2) (K ×ˢ sphere 0 R))
    (HG:∀x∈K,DifferentiableOn ℂ (G x) (closedBall 0 R))
    (J:∀x∈K,∀w,F x w=w^n*G x w):
    ContinuousOn (fun x => G x 0) K:=by
  have D:ContinuousOn (fun p:E × ℂ => p.2^(n+1)) (K ×ˢ sphere (0:ℂ) R):=
    (continuous_snd.pow _).continuousOn
  have N:∀p∈K ×ˢ sphere (0:ℂ) R,p.2^(n+1)≠0:=by
    intro p P
    apply pow_ne_zero
    intro N
    have Q:0=R:=by simpa [N,mem_sphere] using P.2
    linarith
  have B:=HF.div D N
  have C:=compact_circle_param_on hK (fun x w => F x w/w^(n+1)) R R0.le B
  have C0:(2*(Real.pi:ℂ)*I:ℂ)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have L:ContinuousOn (fun x => (2*(Real.pi:ℂ)*I)⁻¹*(∮ w in C(0,R),F x w/w^(n+1))) K:=continuous_const.continuousOn.mul C
  refine L.congr ?_
  intro x X
  symm
  change (2*(Real.pi:ℂ)*I:ℂ)⁻¹*(∮ w in C(0,R),F x w/w^(n+1))=_
  rw [cauchy_divided_center _ _ _ R R0 (HG x X) (J x X),←mul_assoc,inv_mul_cancel₀ C0,one_mul]

theorem analytic_remainder_disk (F G:ℂ→ℂ)(n:ℕ)(R:ℝ)
    (HF:DifferentiableOn ℂ F (closedBall 0 R))(A:AnalyticAt ℂ G 0)
    (J:∀w,F w=w^n*G w):DifferentiableOn ℂ G (closedBall 0 R):=by
  intro z Z
  by_cases E:z=0
  · subst z
    exact A.differentiableAt.differentiableWithinAt
  have N:z^n≠0:=pow_ne_zero _ E
  have H:= (HF z Z).div (differentiableWithinAt_id.pow n) N
  have H0 : (fun w => F w/w^n)=ᶠ[𝓝[closedBall (0:ℂ) R] z] G:=by
    have T:∀ᶠ w in 𝓝[closedBall (0:ℂ) R] z,w≠0:=
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds E)
    filter_upwards [T] with w W
    rw [J,mul_div_cancel_left₀ _ (pow_ne_zero _ W)]
  apply H.congr_of_eventuallyEq H0.symm
  change G z=F z/z^n
  rw [J,mul_div_cancel_left₀ _ N]

#print axioms cauchy_center_param
#print axioms analytic_remainder_disk
end AdS5CFT4.Perturbative.QSC.Transfer

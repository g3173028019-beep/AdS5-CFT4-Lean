import AdS5CFT4.Perturbative.BESDHMFullCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual exterior Cauchy kernel from the oriented DHM contours.
The geometric expansion is valid strictly outside the unit circle,
with a uniform, absolutely summable majorant in its real angle.
The boundary and opposite-sheet analytic continuation are excluded. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter

def exteriorKernel(x:ℂ)(θ:ℝ):ℂ:=circular 1 θ/(x-circular 1 θ)
def exteriorMode(x:ℂ)(θ:ℝ)(n:ℕ):ℂ:=circular (n+1) θ/x^(n+1)

theorem circular_norm(n:ℕ)(θ:ℝ):‖circular n θ‖=1:=by
  unfold circular;exact Complex.norm_exp_ofReal_mul_I _

theorem circular_power(n:ℕ)(θ:ℝ):circular n θ=(circular 1 θ)^n:=by
  unfold circular
  rw [←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem exterior_mode_norm(x:ℂ)(θ:ℝ)(n:ℕ):
    ‖exteriorMode x θ n‖=(1/‖x‖)^(n+1):=by
  rw [exteriorMode,norm_div,circular_norm,norm_pow,div_pow,one_pow]

theorem exterior_geometric(x:ℂ)(X:1<‖x‖)(θ:ℝ):
    HasSum (exteriorMode x θ) (exteriorKernel x θ):=by
  let z:=circular 1 θ/x
  have Z:‖z‖<1:=by
    unfold z;rw [norm_div,circular_norm];exact (div_lt_one (by linarith)).mpr X
  have X0:x≠0:=fun H=>by rw [H,norm_zero] at X;norm_num at X
  have W0:x-circular 1 θ≠0:=by
    intro H
    have E:=congrArg norm (sub_eq_zero.mp H)
    rw [circular_norm] at E
    linarith
  have H:HasSum (fun n:ℕ=>z^(n+1)) (z*(1-z)⁻¹):=by
    convert (hasSum_geometric_of_norm_lt_one Z).mul_left z using 1
    funext n
    rw [pow_succ,mul_comm]
  have E:exteriorMode x θ=(fun n:ℕ=>z^(n+1)):=by
    funext n
    rw [exteriorMode,circular_power,show z=circular 1 θ/x by rfl,div_pow]
  have R:z*(1-z)⁻¹=exteriorKernel x θ:=by
    unfold z exteriorKernel
    have D:1-circular 1 θ/x≠0:=by
      intro E
      apply W0
      have A:=sub_eq_zero.mp E
      field_simp [X0] at A
      exact sub_eq_zero.mpr A
    field_simp [X0,D,W0]
  rw [E,←R];exact H

theorem mode_radius(x:ℂ)(X:1<‖x‖):0≤1/‖x‖∧1/‖x‖<1:=
  ⟨by positivity,(div_lt_one (by linarith)).mpr X⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem radius_summable(a b:ℝ)(A:0≤a)(A':a<1)(B:0≤b)(B':b<1):
    Summable (fun k:ℕ×ℕ=>a^(k.1+1)*b^(k.2+1)):=by
  have SA:Summable (fun n:ℕ=>a^(n+1)):=by
    simpa only [pow_succ] using (summable_geometric_of_lt_one A A').mul_right a
  have SB:Summable (fun n:ℕ=>b^(n+1)):=by
    simpa only [pow_succ] using (summable_geometric_of_lt_one B B').mul_right b
  have A0 (n:ℕ):0≤a^(n+1):=pow_nonneg A _
  have B0 (n:ℕ):0≤b^(n+1):=pow_nonneg B _
  exact Summable.mul_of_nonneg SA SB A0 B0

theorem product_radius_summable(x y:ℂ)(X:1<‖x‖)(Y:1<‖y‖):
    Summable (fun k:ℕ×ℕ=>(1/‖x‖)^(k.1+1)*(1/‖y‖)^(k.2+1)):=
  radius_summable _ _ (mode_radius x X).1 (mode_radius x X).2 (mode_radius y Y).1 (mode_radius y Y).2

def gammaCap(g ℓ:ℝ):ℝ:=|ℓ| * (4 * |g|)+2*(((4 * |g|)^3/6)*(2*zeta 3))
theorem gammaCap_nonneg(g ℓ:ℝ):0≤gammaCap g ℓ:=by
  unfold gammaCap;positivity [(zetaPos (by decide:1<3)).le]

theorem gammaKernel_bound(g ℓ:ℝ)(p:ℝ×ℝ):‖gammaKernel g ℓ p‖≤gammaCap g ℓ:=by
  have E:∀ᵐ t:ℝ ∂timeMeasure,‖regDensity (argument g p) t‖≤
      ((4 * |g|)^3/6)*boseMoment 2 t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    apply (regDensity_bound _ T).trans
    apply mul_le_mul_of_nonneg_right _ (bose_nonneg 2 T)
    gcongr
    exact argument_bound g p
  have B:=norm_integral_le_of_norm_le ((bose_L1 2 (by decide)).const_mul ((4 * |g|)^3/6)) E
  rw [integral_const_mul,bose_eval 2 (by decide)] at B
  unfold gammaKernel gammaPhase gammaCap
  rw [Real.norm_eq_abs]
  calc
    _≤|ℓ*argument g p|+|2*(∫t,regDensity (argument g p) t ∂timeMeasure)|:=abs_add_le _ _
    _≤_:=by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
      apply add_le_add (mul_le_mul_of_nonneg_left (argument_bound g p) (abs_nonneg ℓ))
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.norm_eq_abs] at B
      norm_num at B ⊢
      exact B

#print axioms exterior_geometric
#print axioms gammaKernel_bound
end AdS5CFT4.Perturbative.BES

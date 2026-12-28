import AdS5CFT4.Protected.GlobalCylinderAngularNorm

/-! Actual S³ zonal Gegenbauer basis used for the ordinary
four-dimensional radial conformal block. Reuse the already
proved true round angular norm and finite unit-circle word.
The normalization is at η=1, including the pole values,
with no singular quotient in the definition. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Complex Finset
open AdS5CFT4.Protected.GlobalCylinder
open scoped BigOperators Interval

def angular(j:ℕ)(θ:ℝ):ℝ:=gegenOne j (Real.cos θ)/(j+1:ℝ)
def projectionKernel(j:ℕ)(θ:ℝ):ℝ:=
  (2/π)*(j+1:ℝ)*gegenOne j (Real.cos θ)*(Real.sin θ)^2

lemma angular_cont(j:ℕ):Continuous (angular j):=
  (gegenOne_cont j).comp Real.continuous_cos |>.div_const _

lemma kernel_cont(j:ℕ):Continuous (projectionKernel j):=by
  unfold projectionKernel
  exact ((continuous_const.mul ((gegenOne_cont j).comp Real.continuous_cos)).mul
    (Real.continuous_sin.pow 2))

theorem actual_Gegenbauer_bound(j:ℕ)(θ:ℝ):
    ‖gegenOne j (Real.cos θ)‖≤(j+1:ℝ):=by
  let z:ℂ:=Complex.exp ((θ:ℂ)*Complex.I)
  let w:ℂ:=Complex.exp ((-θ:ℝ)*Complex.I)
  have Z:‖z‖=1:=Complex.norm_exp_ofReal_mul_I θ
  have W:‖w‖=1:=Complex.norm_exp_ofReal_mul_I (-θ)
  have S:z+w=2*(Real.cos θ:ℂ):=by
    dsimp [z,w]
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring
  have P:z*w=1:=by
    dsimp [z,w]
    rw [←Complex.exp_add]
    push_cast
    rw [show (θ:ℂ)*Complex.I+(-↑θ)*Complex.I=0 by ring,Complex.exp_zero]
  have E:=true_word S P j
  rw [gegenOne_cast] at E
  calc
    _=‖angularWord j z w‖:=by rw [E,Complex.norm_real]
    _≤∑k∈range (j+1),‖z^(j-k)*w^k‖:=norm_sum_le _ _
    _=j+1:=by simp [norm_mul,norm_pow,Z,W]

theorem actual_angular_bound(j:ℕ)(θ:ℝ):‖angular j θ‖≤1:=by
  unfold angular
  rw [norm_div,Real.norm_of_nonneg (by positivity:0≤(j+1:ℝ))]
  exact (div_le_one (by positivity)).2 (actual_Gegenbauer_bound j θ)

lemma kernel_bound(j:ℕ)(θ:ℝ):‖projectionKernel j θ‖≤(2/π)*(j+1:ℝ)^2:=by
  unfold projectionKernel
  have Q:‖Real.sin θ‖≤1:=by simpa [Real.norm_eq_abs] using abs_sin_le_one θ
  have R:‖Real.sin θ‖^2≤1:=by
    simpa using pow_le_pow_left₀ (norm_nonneg _) Q 2
  simp only [norm_mul,norm_pow,Real.norm_of_nonneg (by positivity:0≤2/π),
    Real.norm_of_nonneg (by positivity:0≤(j+1:ℝ))]
  calc
    _≤(2/π)*(j+1:ℝ)*‖gegenOne j (Real.cos θ)‖*1:=mul_le_mul_of_nonneg_left R (by positivity)
    _≤(2/π)*(j+1:ℝ)*(j+1)*1:=by gcongr;exact actual_Gegenbauer_bound j θ
    _=_:=by ring

/-- The genuine normalized angular read at level k against
spin j. The 2/π and (j+1) combine the actual S³ measure and
the pole normalization of the ordinary block. -/
theorem actual_angular_projection(j k:ℕ):
    (∫ θ in (0:ℝ)..π,angular k θ*projectionKernel j θ)=
      if j=k then 1 else 0:=by
  have E:(∫ θ in (0:ℝ)..π,angular k θ*projectionKernel j θ)=
      ((2/π)*(j+1:ℝ)/(k+1:ℝ))*
        (∫ θ in (0:ℝ)..π,Real.sin ((k+1:ℝ)*θ)*Real.sin ((j+1:ℝ)*θ)):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    unfold angular projectionKernel
    dsimp
    have X:=sine_identity k θ
    have Y:=sine_identity j θ
    rw [←X,←Y]
    ring
  rw [E,sin_pair]
  by_cases H:j=k
  · subst k
    simp only [ite_true]
    field_simp [pi_ne_zero,(show (j+1:ℝ)≠0 by positivity)] <;>ring
  · simp [H,Ne.symm H]

#print axioms actual_Gegenbauer_bound
#print axioms actual_angular_bound
#print axioms actual_angular_projection
end AdS5CFT4.SUSY.RadialAngular

import AdS5CFT4.Localization.SphereBridgeHermitian
/-! # Integrable domination for the actual Hermitian Wilson exponential
The genuine Hermitian colour frame gives an exact Frobenius norm.
The submultiplicative operator norm is controlled by a finite
absolute-linear function of the original independent real increment
coordinates. Its exponential is integrable under the original
finite Gaussian product, for arbitrary fixed real source strengths.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped Matrix Matrix.Norms.Operator
namespace AdS5CFT4.Localization.SphereBridge
open DGWGapGaussian AdS5CFT4.Protected.WickReal.Herm
def frob{N:ℕ}(X:MatN N):ℝ:=(open scoped Matrix.Norms.Frobenius in ‖X‖)
theorem material_frob_sq{N:ℕ}(u:Edge N→ℝ):frob (material u)^2=∑e,u e^2:=by
  have H:((frob (material u))^2:ℂ)=Matrix.trace (material u*(material u)ᴴ):=
    (open scoped Matrix.Norms.Frobenius in Matrix.frobenius_norm_sq_eq_trace (material u))
  rw [(hermitian u).eq,actual_trace_square] at H
  exact_mod_cast H
theorem material_frob_nonneg{N:ℕ}(u:Edge N→ℝ):0≤frob (material u):=(open scoped Matrix.Norms.Frobenius in norm_nonneg _)
theorem material_frob_bound{N:ℕ}(u:Edge N→ℝ):frob (material u)≤∑e,|u e|:=by
  have H:=sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun e:Edge N↦|u e|) (fun _ _↦abs_nonneg _)
  simp_rw [sq_abs] at H
  rw [←material_frob_sq] at H
  have A:=material_frob_nonneg u
  have B:0≤∑e,|u e|:=sum_nonneg (fun _ _↦abs_nonneg _)
  nlinarith
theorem material_op_bound{N:ℕ}(u:Edge N→ℝ):‖material u‖≤sqrt N*∑e,|u e|:=by
  have H:=Matrix.linfty_opNorm_le_sqrt_card_mul_frobenius_norm (material u)
  rw [Fintype.card_fin] at H
  exact H.trans (mul_le_mul_of_nonneg_left (material_frob_bound u) (sqrt_nonneg _))
theorem abs_linear_bound{m:ℕ}(a:Fin m→ℝ)(z:cartan m):|lin a z|≤∑j,|a j| *|z j|:=by
  unfold lin
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun j↦a j*z j) univ
def amplitude{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(j:Fin m):ℝ:=
    sqrt N*|t| *|g/sqrt (totalArea d)| *|coeff d i j|
theorem amplitude_nonneg{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(j:Fin m):
    0≤amplitude (N:=N) g t d i j:=by unfold amplitude;positivity
def incrementBound{N m:ℕ}(a:Fin m→ℝ)(z:ColourState N m):ℝ:=
    ∑e:Edge N,∑j:Fin m,a j*|z e j|
theorem matrix_source_bound{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):
    ‖(t:ℂ)•matrixBridge g d i z‖≤ incrementBound (amplitude (N:=N) g t d i) z:=by
  unfold matrixBridge colourBridge
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  calc _≤|t| *(sqrt N*∑e:Edge N,|g/sqrt (totalArea d)*bridge d i (z e)|):=
        mul_le_mul_of_nonneg_left (material_op_bound _) (abs_nonneg _)
    _=∑e:Edge N,(|t| * sqrt N * |g/sqrt (totalArea d)|)*|lin (coeff d i) (z e)|:=by
      unfold bridge
      simp only [abs_mul,Finset.mul_sum,mul_assoc]
    _≤ incrementBound (amplitude (N:=N) g t d i) z:=by
      unfold incrementBound
      apply sum_le_sum
      intro e _
      have H:=mul_le_mul_of_nonneg_left (abs_linear_bound (coeff d i) (z e))
        (show 0≤|t| * sqrt N * |g/sqrt (totalArea d)| by positivity)
      rw [mul_sum] at H
      refine H.trans_eq ?_
      apply sum_congr rfl
      intro j _
      unfold amplitude
      ring
theorem abs_exp_i(c:ℝ):Integrable (fun x:ℝ↦exp (c*|x|)) stdGaussian:=by
  have H:Integrable (fun x:ℝ↦exp (c*x)+exp ((-c)*x)) stdGaussian:=
    (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) c).add (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) (-c))
  have J:Continuous (fun x:ℝ↦exp (c*|x|)):=by fun_prop
  refine Integrable.mono' H J.aestronglyMeasurable (ae_of_all _ ?_)
  intro x
  rw [norm_of_nonneg (exp_nonneg _)]
  rcases le_total 0 x with X|X
  · rw [abs_of_nonneg X];exact le_add_of_nonneg_right (exp_nonneg _)
  · rw [abs_of_nonpos X]
    have E:c*(-x)=(-c)*x:=by ring
    rw [E]
    exact le_add_of_nonneg_left (show 0≤exp (c*x) from exp_nonneg _)
theorem cartan_exp_i{m:ℕ}(a:Fin m→ℝ):
    Integrable (fun x:cartan m↦exp (∑j,a j*|x j|)) (gaussianCartan m):=by
  simp_rw [Real.exp_sum]
  exact Integrable.fintype_prod (f:=fun j x↦exp (a j*|x|)) (μ:=fun _:Fin m↦stdGaussian) (fun j↦abs_exp_i (a j))
theorem increment_exp_i{N m:ℕ}(a:Fin m→ℝ):
    Integrable (fun z:ColourState N m↦exp (incrementBound a z)) (colourMeasure N m):=by
  unfold incrementBound colourMeasure
  have E(z:ColourState N m):exp (∑e:Edge N,∑j:Fin m,a j*|z e j|)=∏e:Edge N,exp (∑j:Fin m,a j*|z e j|):=Real.exp_sum _ _
  simp_rw [E]
  exact Integrable.fintype_prod (f:=fun (_:Edge N) (x:cartan m)↦exp (∑j,a j*|x j|)) (μ:=fun _↦gaussianCartan m) (fun _↦cartan_exp_i a)
theorem increment_add{N m:ℕ}(a b:Fin m→ℝ)(z:ColourState N m):
    incrementBound a z+incrementBound b z=incrementBound (a+b) z:=by
  unfold incrementBound
  simp_rw [Pi.add_apply,add_mul,sum_add_distrib]
theorem matrix_pair_norm_bound{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):
    ‖(t:ℂ)•matrixBridge g d i z‖+‖(s:ℂ)•matrixBridge g d k z‖≤
      incrementBound (amplitude (N:=N) g t d i + amplitude (N:=N) g s d k) z:=by
  rw [←increment_add]
  exact add_le_add (matrix_source_bound g t d i z) (matrix_source_bound g s d k z)
#print axioms material_frob_sq
#print axioms matrix_source_bound
#print axioms increment_exp_i
#print axioms matrix_pair_norm_bound
end AdS5CFT4.Localization.SphereBridge

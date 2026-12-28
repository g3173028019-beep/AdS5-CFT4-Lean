import AdS5CFT4.Localization.OneBoxCubicSource
import AdS5CFT4.Localization.OneBoxFirstMomentContinuous
import AdS5CFT4.Localization.OneBoxMeasured
import AdS5CFT4.Localization.MassLocalPolynomial
/-! # True collision-safe cubic local/mass insertion

The actual mixed pointwise source jet has a globally regular realization
under the original finite-rank Gaussian-Weyl measure, in the traceless
Cartan convention. Polynomial domination proves it is really integrable.
This statement measures the local source jet; interchange of all
source derivatives with the full sourced massive integral is distinct. -/
noncomputable section
open MeasureTheory Finset Complex Filter MvPolynomial
namespace AdS5CFT4.Localization.OneBox
open MassLinear MassLocal

def scaledSU{N:ℕ}(s:ℝ)(x:cartan N):Fin N→ℝ:=
  fun i↦s*(x i-(∑j:Fin N,x j)/(N:ℝ))

theorem scaledSU_injective{N:ℕ}(x:cartan N)(s:ℝ)(S:s≠0)(A:Function.Injective x):
    Function.Injective (scaledSU s x):=by
  intro i j E
  unfold scaledSU at E
  have J:=mul_left_cancel₀ S E
  exact A (by linarith only [J])

theorem scaledSU_cont{N:ℕ}(s:ℝ):Continuous (scaledSU (N:=N) s):=by
  unfold scaledSU;fun_prop

theorem scaledSU_bound{N:ℕ}(H:0<N)(s:ℝ)(x:cartan N)(i:Fin N):
    |scaledSU s x i|≤2* |s| *size x:=by
  have A:1≤(N:ℝ):=by exact_mod_cast H
  have B:0<(N:ℝ):=lt_of_lt_of_le zero_lt_one A
  unfold scaledSU
  rw [abs_mul]
  have P:|(∑j:Fin N,x j)/(N:ℝ)|≤size x:=by
    rw [abs_div,abs_of_pos B]
    apply (div_le_iff₀ B).mpr
    exact (abs_sum_le_sum_abs _ _).trans (by simpa [size,one_mul] using mul_le_mul_of_nonneg_left A (size_nonneg x))
  have Q:|x i-(∑j:Fin N,x j)/(N:ℝ)|≤2*size x:=by
    calc
      _≤|x i|+|(∑j:Fin N,x j)/(N:ℝ)|:=abs_sub _ _
      _≤_:=by linarith [coord_le x i,P]
  nlinarith [mul_le_mul_of_nonneg_left Q (abs_nonneg s)]

def cubicPoly(N:ℕ)(s:ℝ):Poly N:=
    ∑i:Fin N,(C s*(X i-(C ((N:ℝ)⁻¹))*(∑j:Fin N,X j)))^3

theorem cubic_eval{N:ℕ}(s:ℝ)(x:cartan N):
    eval x (cubicPoly N s)=cubicTrace (scaledSU s x):=by
  simp [cubicPoly,cubicTrace,scaledSU,div_eq_mul_inv,mul_comm ((N:ℝ)⁻¹)]

theorem marked_continuous{N:ℕ}:Continuous (cubicMarkedHessian (N:=N)):=by
  unfold cubicMarkedHessian
  exact continuous_const.mul first_moment_continuous

theorem marked_global_bound{N:ℕ}(x:cartan N):|cubicMarkedHessian x|≤48*size x:=by
  unfold cubicMarkedHessian
  rw [abs_mul,abs_of_pos (by positivity:0<12/Real.pi)]
  have E:=mul_le_mul_of_nonneg_left (first_moment_bound x) (show 0≤12/Real.pi by positivity)
  convert E using 1
  field_simp [Real.pi_ne_zero];unfold size;ring

theorem marked_SU_bound{N:ℕ}(N0:0<N)(s:ℝ)(x:cartan N):
    |cubicMarkedHessian (scaledSU s x)|≤96*(N:ℝ)* |s| *size x:=by
  refine (marked_global_bound _).trans ?_
  have E:size (scaledSU s x)≤∑_i:Fin N,2* |s| *size x:=sum_le_sum (fun i _↦scaledSU_bound N0 s x i)
  simp at E
  nlinarith [E]

theorem local_poly_marked_int{N:ℕ}(N0:0<N)(s:ℝ)(p:Poly N):
    Integrable (fun x:cartan N↦eval x p*cubicMarkedHessian (scaledSU s x)) (weylMeasure N):=by
  obtain ⟨c,b,C,B,H⟩:=exp_bound p
  apply ((size_exp N (b+1)).const_mul (c*(96*(N:ℝ)* |s|))).mono'
    ((eval_measurable p).aestronglyMeasurable.mul ((marked_continuous.comp (scaledSU_cont s)).aestronglyMeasurable))
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |eval x p*cubicMarkedHessian (scaledSU s x)|≤_
  rw [abs_mul]
  have D:=marked_SU_bound N0 s x
  have E:size x≤Real.exp (size x):=by linarith [Real.add_one_le_exp (size x)]
  calc
    _≤(c*Real.exp (b*size x))*(96*(N:ℝ)* |s| *size x):=
      mul_le_mul (H x) D (abs_nonneg _) (by positivity)
    _≤(c*(96*(N:ℝ)* |s|))*Real.exp ((b+1)*size x):=by
      rw [add_mul,one_mul,Real.exp_add]
      nlinarith [mul_le_mul_of_nonneg_left E (show 0≤c*(96*(N:ℝ)* |s|)*Real.exp (b*size x) by positivity)]

theorem local_poly_mass_int{N:ℕ}(s:ℝ)(p:Poly N):
    Integrable (fun x:cartan N↦eval x p*regularHessian (scaledSU s x)) (weylMeasure N):=by
  obtain ⟨c,b,C,B,H⟩:=exp_bound p
  apply ((size_exp N b).const_mul (c*(2*(N:ℝ)))).mono'
    ((eval_measurable p).aestronglyMeasurable.mul ((regular_continuous.comp (scaledSU_cont s)).aestronglyMeasurable))
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |eval x p*regularHessian (scaledSU s x)|≤_
  rw [abs_mul,abs_of_nonpos (global_regular_bound (scaledSU s x)).2]
  have E:=mul_le_mul (H x) (show -regularHessian (scaledSU s x)≤2*(N:ℝ) by linarith [(global_regular_bound (scaledSU s x)).1])
    (neg_nonneg.mpr (global_regular_bound _).2) (show 0≤c*Real.exp (b*size x) by positivity)
  convert E using 1
  ring

def localMixed{N:ℕ}(s:ℝ)(x:cartan N):ℝ:=
  -(deriv (fun u:ℝ↦deriv (fun v:ℝ↦
      deriv (deriv (fun m:ℝ↦(sourcedPoint (scaledSU s x) m u v).re)) 0) 0) 0)

def regularMixed{N:ℕ}(s:ℝ)(x:cartan N):ℝ:=
    (cubicTrace (scaledSU s x))^2*regularHessian (scaledSU s x)-
      cubicTrace (scaledSU s x)*cubicMarkedHessian (scaledSU s x)

theorem local_mixed_ae{N:ℕ}(s:ℝ)(S:s≠0):localMixed (N:=N) s=ᵐ[weylMeasure N] regularMixed s:=by
  filter_upwards [weyl_regular (N:=N)] with x X
  have A:=scaledSU_injective x s S X
  unfold localMixed regularMixed
  simp_rw [sourced_mass_actual _ A]
  exact cubic_mixed_local _ A

theorem regular_mixed_integrable{N:ℕ}(N0:0<N)(s:ℝ):Integrable (regularMixed (N:=N) s) (weylMeasure N):=by
  have H:=local_poly_mass_int s ((cubicPoly N s)^2)
  have J:=local_poly_marked_int N0 s (cubicPoly N s)
  unfold regularMixed
  have E:Integrable ((fun x:cartan N↦cubicTrace (scaledSU s x)^2*regularHessian (scaledSU s x)) -
      fun x:cartan N↦cubicTrace (scaledSU s x)*cubicMarkedHessian (scaledSU s x)) (weylMeasure N):=by
    simpa only [map_pow,cubic_eval] using H.sub J
  exact E

theorem local_mixed_integrable{N:ℕ}(N0:0<N)(s:ℝ)(S:s≠0):
    Integrable (localMixed (N:=N) s) (weylMeasure N):=
  (regular_mixed_integrable N0 s).congr (local_mixed_ae s S).symm

theorem measured_cubic_jet{N:ℕ}(s:ℝ)(S:s≠0):
    (∫x,localMixed (N:=N) s x ∂weylMeasure N)/partition N=
    (∫x,regularMixed (N:=N) s x ∂weylMeasure N)/partition N:=by
  rw [integral_congr_ae (local_mixed_ae s S)]

#print axioms local_mixed_integrable
#print axioms measured_cubic_jet
end AdS5CFT4.Localization.OneBox

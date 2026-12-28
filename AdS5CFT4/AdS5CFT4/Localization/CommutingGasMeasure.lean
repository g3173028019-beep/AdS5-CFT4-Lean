import AdS5CFT4.Localization.CommutingOrbitGram
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Actual finite-colour six-dimensional Gaussian eigenvalue gas
This is the commuting-minisuperspace effective probability
density J(x) exp(-a‖x‖²), after the independently computed orbit
Gram. Uniform integrable domination of every radial polynomial
moment is needed before differentiating the partition function.
It is not the S⁴ Hermitian one-matrix localization measure.
-/
open Real Filter Set MeasureTheory Finset Complex
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingGasMeasure
open CommutingOrbitGram

def count(n:ℕ):ℕ:=Fintype.card (Pair n)
def shape(n:ℕ):ℕ:=3*n+count n
def S{n:ℕ}(x:V n):ℝ:=‖x‖^2
def moment{n:ℕ}(k:ℕ)(a:ℝ)(x:V n):ℝ:=jacobian x*(S x)^k*Real.exp (-a*S x)
def Z(n:ℕ)(k:ℕ)(a:ℝ):ℝ:=∫x:V n,moment k a x

theorem coord_le{n:ℕ}(x:V n)(i:Fin n×Fin 6):(x i)^2≤S x:=by
  unfold S;rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs,sq_abs]
  exact single_le_sum (fun j _ ↦sq_nonneg (x j)) (mem_univ i)
theorem dist_bound{n:ℕ}(x:V n)(p:Pair n):dist2 x p≤24*S x:=by
  unfold dist2
  calc
    _ ≤ (∑i:Fin 6,4*S x) := by
      apply sum_le_sum;intro i _
      unfold diff
      nlinarith only [coord_le x (hi p,i),coord_le x (lo p,i),sq_nonneg (x (hi p,i)+x (lo p,i))]
    _=24*S x:=by simp <;>ring
theorem jac_bound{n:ℕ}(x:V n):jacobian x≤(24*S x)^(count n):=by
  rw [jac_eq,count,←Finset.card_univ,←prod_const]
  exact Finset.prod_le_prod₀ (fun p _ ↦nonneg x p) (fun p _ ↦dist_bound x p)

theorem cont_coord{n:ℕ}(i:Fin n×Fin 6):Continuous (fun x:V n ↦x i):=PiLp.continuous_apply 2 _ i
theorem cont_dist{n:ℕ}(p:Pair n):Continuous (fun x:V n ↦dist2 x p):=by
  unfold dist2 diff;apply continuous_finsetSum;intro i _
  exact ((cont_coord (hi p,i)).sub (cont_coord (lo p,i))).pow 2
theorem cont_jac{n:ℕ}:Continuous (jacobian (n:=n)):=by
  unfold jacobian;apply continuous_finsetProd;intro p _
  exact cont_dist p
theorem moment_cont(n k:ℕ)(a:ℝ):Continuous (moment (n:=n) k a):=by
  unfold moment S
  exact (cont_jac.mul ((continuous_norm.pow 2).pow k)).mul (Real.continuous_exp.comp ((continuous_norm.pow 2).const_mul (-a)))

theorem simple_gaussian{n:ℕ}{a:ℝ}(A:0<a):Integrable (fun x:V n ↦Real.exp (-a*S x)):=by
  have H:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b:=(a:ℂ)) (by simpa using A) (0:ℂ) (0:V n)
  apply H.norm.congr
  exact Eventually.of_forall (fun x ↦by
    simp [S,Complex.norm_exp,Complex.mul_re,←Complex.ofReal_pow])

def cap(n k:ℕ)(a:ℝ):ℝ:=(24:ℝ)^count n*(2/a)^(count n+k)*((count n+k).factorial:ℝ)
theorem moment_bound{n k:ℕ}{a:ℝ}(A:0<a)(x:V n):
    ‖moment k a x‖≤cap n k a*Real.exp (-(a/2)*S x):=by
  have H:0≤S x:=sq_nonneg _
  have J:0≤jacobian x:=jac_nonneg x
  have E:0≤moment k a x:=by unfold moment;positivity
  rw [Real.norm_eq_abs,abs_of_nonneg E]
  calc moment k a x≤(24*S x)^count n*(S x)^k*Real.exp (-a*S x):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (jac_bound x) (pow_nonneg H k)) (exp_pos _).le
    _=(24:ℝ)^count n*(S x)^(count n+k)*Real.exp (-a*S x):=by rw [mul_pow,pow_add];ring
    _=(24:ℝ)^count n*(2/a)^(count n+k)*((a/2)*S x)^(count n+k)*Real.exp (-a*S x):=by
      have K:(2/a)*(a/2*S x)=S x:=by field_simp [A.ne'] <;>ring
      have L:=congrArg (fun v:ℝ ↦(24:ℝ)^count n*v^(count n+k)*Real.exp (-a*S x)) K.symm
      simpa only [mul_pow,mul_assoc] using L
    _≤(24:ℝ)^count n*(2/a)^(count n+k)*(Real.exp (a/2*S x)*((count n+k).factorial:ℝ))*Real.exp (-a*S x):=by
      have K:0<((count n+k).factorial:ℝ):=by positivity
      have L:((a/2)*S x)^(count n+k)≤Real.exp (a/2*S x)*((count n+k).factorial:ℝ):=
        (div_le_iff₀ K).mp (Real.pow_div_factorial_le_exp (a/2*S x) (by positivity) (count n+k))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L (by positivity)) (exp_pos _).le
    _=cap n k a*Real.exp (-(a/2)*S x):=by
      unfold cap
      rw [show (24:ℝ)^count n*(2/a)^(count n+k)*(Real.exp (a/2*S x)*((count n+k).factorial:ℝ))*Real.exp (-a*S x)=
        (24:ℝ)^count n*(2/a)^(count n+k)*((count n+k).factorial:ℝ)*(Real.exp (a/2*S x)*Real.exp (-a*S x)) by ring,
        ←Real.exp_add,show a/2*S x+-a*S x= -(a/2)*S x by ring]
theorem moment_L1{n k:ℕ}{a:ℝ}(A:0<a):Integrable (moment (n:=n) k a):=
  ((simple_gaussian (n:=n) (by positivity:0<a/2)).const_mul (cap n k a)).mono'
    (moment_cont n k a).aestronglyMeasurable (Eventually.of_forall (moment_bound A))

def witness(n:ℕ):V n:=WithLp.toLp 2 (fun p:Fin n×Fin 6 ↦(p.1.val:ℝ))
theorem witness_positive(n:ℕ):0<jacobian (witness n):=by
  unfold jacobian
  apply prod_pos;intro p _
  have H:((hi p).val:ℝ)≠((lo p).val:ℝ):=by
    intro E;apply (ordered p).ne;apply Fin.ext;exact_mod_cast E.symm
  have E:(∑i:Fin 6,((witness n) (hi p,i)-(witness n) (lo p,i))^2)>0:=by
    apply (sq_pos_of_ne_zero (sub_ne_zero.mpr H)).trans_le
    exact single_le_sum (f:=fun i:Fin 6 ↦((witness n) (hi p,i)-(witness n) (lo p,i))^2)
      (fun i _ ↦sq_nonneg _) (mem_univ 0)
  exact E

theorem Z_pos(n:ℕ){a:ℝ}(A:0<a):0<Z n 0 a:=by
  unfold Z
  apply (integral_pos_iff_support_of_nonneg (fun x ↦by unfold moment;positivity [jac_nonneg x]) (moment_L1 A)).mpr
  apply (isOpen_ne_fun (moment_cont n 0 a) continuous_const).measure_pos (μ:=volume)
  refine ⟨witness n,?_⟩
  unfold moment
  exact (mul_pos (mul_pos (witness_positive n) (by simp)) (exp_pos _)).ne'

#print axioms moment_L1
#print axioms Z_pos
end AdS5CFT4.Localization.CommutingGasMeasure

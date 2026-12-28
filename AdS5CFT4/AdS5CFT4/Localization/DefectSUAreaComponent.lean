import AdS5CFT4.Localization.DefectSUAreaAddition
import AdS5CFT4.Localization.SpectralMoments
import Mathlib.Probability.Moments.MGFAnalytic
/-! Literal traceless Hermitian Weyl eigenvalue and independent real
Gaussian noise on a product measure. Every component has all actual
exponential moments. No center subtraction is interpreted as a
formal inverse Gaussian measure. -/
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace AdS5CFT4.Localization.DefectSUArea
open AdS5CFT4.Localization DefectFiniteLoop

def noise(n m:ℕ)(z:ℝ):ℝ:=sqrt (2*z*(c (n+1)-c (m+1)))
def component(n m:ℕ)(z:ℝ)(j:Fin (m+1))(x:cartan (m+1)×ℝ):ℝ:=
  sqrt z*traceFree x.1 j+noise n m z*x.2
def prodLaw(m:ℕ):Measure (cartan (m+1)×ℝ):=(weylMeasure (m+1)).prod stdGaussian

theorem areaWeyl_finite (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [integral_weylMeasure]
  simpa [partition,sourceIntegral,sourceWeight] using (partition_pos N).ne'

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=areaWeyl_finite N

theorem c_mono{m n:ℕ}(H:m≤n):c (m+1)≤c (n+1):=by
  unfold c
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  simp only [Nat.cast_add,Nat.cast_one]
  gcongr

theorem centerSource_eq{m:ℕ}(j:Fin (m+1))(t:ℝ)(x:cartan (m+1)):
    sourceWeight (fun i↦singleSource j t i-t/(m+1:ℕ)) x=
      weylWeight x*exp (t*traceFree x j):=by
  unfold sourceWeight
  rw [←exp_sum]
  congr 2
  simp_rw [sub_mul,sum_sub_distrib]
  have A:(∑i:Fin (m+1),singleSource j t i*x i)=t*x j:=by
    rw [sum_eq_single j]
    · simp [singleSource]
    · intro k _ K;simp [singleSource,K]
    · simp
  rw [A,←mul_sum,traceFree]
  ring

theorem center_weight_L1(m:ℕ)(j:Fin (m+1))(t:ℝ):
    Integrable (fun x:cartan (m+1)↦exp (t*traceFree x j)) (weylMeasure (m+1)):=by
  have C:Measurable (weylWeight (N:=m+1)):=by
    simp_rw [show (weylWeight:cartan (m+1)→ℝ)=fun x↦(∏i:Fin (m+1),∏j∈Finset.Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  unfold weylMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan (m+1)↦ENNReal.ofReal (weylWeight x))
      (ENNReal.measurable_ofReal.comp C).aemeasurable (by simp)]
  apply (integrable_sourceWeight (fun i↦singleSource j t i-t/(m+1:ℕ))).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul,centerSource_eq]

theorem component_L1(n m:ℕ)(z t:ℝ)(j:Fin (m+1)):
    Integrable (fun x↦exp (t*component n m z j x)) (prodLaw m):=by
  have A:=center_weight_L1 m j (t*sqrt z)
  have B:Integrable (fun y:ℝ↦exp (t*noise n m z*y)) stdGaussian:=by
    simpa only [pow_zero,one_mul] using integrable_tiltedMoment 0 (t*noise n m z)
  apply (A.mul_prod B).congr
  filter_upwards with x
  unfold component
  rw [←exp_add]
  congr 1;ring

theorem component_domain(n m:ℕ)(z t:ℝ)(j:Fin (m+1)):
    t∈interior (integrableExpSet (component n m z j) (prodLaw m)):=by
  have E:integrableExpSet (component n m z j) (prodLaw m)=univ:=by
    ext s;simp [integrableExpSet,component_L1 n m z s j]
  rw [E,interior_univ];simp

theorem component_mgf(n m:ℕ)(z t:ℝ)(j:Fin (m+1)):
    mgf (component n m z j) (prodLaw m) t=
      exp ((t*noise n m z)^2/2)*(∫x:cartan (m+1),weylWeight x*exp (t*sqrt z*traceFree x j) ∂gaussianCartan (m+1)):=by
  unfold mgf prodLaw component
  have E(x:cartan (m+1)×ℝ):exp (t*(sqrt z*traceFree x.1 j+noise n m z*x.2))=
      exp (t*sqrt z*traceFree x.1 j)*exp (t*noise n m z*x.2):=by rw [←exp_add];congr 1;ring
  simp_rw [E]
  rw [integral_prod_mul (fun x:cartan (m+1)↦exp (t*sqrt z*traceFree x j)) (fun y:ℝ↦exp (t*noise n m z*y)),integral_weylMeasure,show (∫y:ℝ,exp (t*noise n m z*y) ∂stdGaussian)=exp ((t*noise n m z)^2/2) by
    simpa [tiltedMoment] using tiltedMoment_zero (t*noise n m z)]
  ring

theorem component_sum(n m:ℕ){z:ℝ}(Z:0≤z)(M:m≤n)(t:ℝ):
    (∑j:Fin (m+1),mgf (component n m z j) (prodLaw m) t)/partition (m+1)=
      exp (c (n+1)*z*t^2)*associatedAtNeg (m+1) (z*t^2):=by
  have H:0≤2*z*(c (n+1)-c (m+1)):=by positivity [sub_nonneg.mpr (c_mono M)]
  have P:0<partition (m+1):=partition_pos _
  have J:((m+1:ℕ):ℝ)≠0:=by exact_mod_cast Nat.succ_ne_zero m
  have E:exp ((t*noise n m z)^2/2)=exp ((c (n+1)-c (m+1))*z*t^2):=by
    unfold noise
    rw [mul_pow,sq_sqrt H];congr 1;ring
  simp_rw [component_mgf,E]
  rw [←mul_sum]
  have S:(∑j:Fin (m+1),∫x:cartan (m+1),weylWeight x*exp (t*sqrt z*traceFree x j) ∂gaussianCartan (m+1))=
      ((m+1:ℕ):ℝ)*partition (m+1)*wilsonSU (m+1) (t*sqrt z):=by
    unfold wilsonSU
    field_simp [J,P.ne'] <;> ring
  rw [S,wilsonSU_factor (m+1) (by omega),wilson_associated]
  rw [show (t*sqrt z)^2=z*t^2 by rw [mul_pow,sq_sqrt Z];ring]
  have Cexp:exp ((c (n+1)-c (m+1))*z*t^2)*exp (-(z*t^2)/(2*(m+1:ℕ)))*exp (z*t^2/2)=exp (c (n+1)*z*t^2):=by
    rw [←exp_add,←exp_add]
    congr 1
    unfold c
    field_simp [J,show ((n+1:ℕ):ℝ)≠0 by exact_mod_cast Nat.succ_ne_zero n] <;> ring
  rw [←Cexp]
  field_simp [J,P.ne'] <;> ring

#print axioms component_mgf
#print axioms component_sum
end AdS5CFT4.Localization.DefectSUArea

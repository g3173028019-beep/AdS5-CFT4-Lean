import AdS5CFT4.Gauge.ShearEuclJostMode
import AdS5CFT4.Gauge.ShearRealJostEquation
/-! Genuine differentiated damped Volterra equation, with optical momentum.
The growing exponential never represents a mode; it only forms the
bounded product with the damped integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont)
open scoped Topology
theorem grow_d (Q:ℝ) (B:Band) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>(grow Q B x:ℂ)) (((2*Q*speed B t:ℝ):ℂ)*(grow Q B t:ℂ)) t:=by
  have s:=rad_interior B ht.2
  have D:=((dT ⟨by linarith [s.1],s.2⟩).comp t (rad_deriv B ht)).const_mul (2*Q)
  apply (D.exp.ofReal_comp).congr_deriv
  unfold grow speed;simp only [Function.comp_apply];push_cast;ring
def envlE (Q:ℝ) (h:0<Q) (t:ℝ):ℂ:=extn (ingoingE Q h) t
def envPrimeE (Q:ℝ) (h:0<Q) (t:ℝ):ℂ:= -growTail Q (narrow Q h) (ingoingE Q h) t
theorem dAmp_cancel (Q:ℝ) (B:Band) (U:S) {t:ℝ} (h:t<1):
    (grow Q B t:ℂ)*dAmp Q B U t=amp B U t:=by
  unfold dAmp
  have e:((grow Q B t:ℂ)*(decay Q B t:ℂ))=1:=by exact_mod_cast kernel_diagonal Q B h
  rw [←mul_assoc,e,one_mul]
theorem growTail_d {Q:ℝ} (h:0<Q) (B:Band) (U:S) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (growTail Q B U) ((2*(Q:ℂ)*(speed B t:ℂ))*growTail Q B U t-amp B U t) t:=by
  have J:=tail_d (dAmp_measurable Q B U) (dAmp_bound h B U) (dAmp_contAt ht.2 Q B U)
  apply ((grow_d Q B ht).mul J).congr_deriv
  have E:(grow Q B t:ℂ)*(-dAmp Q B U t)= -amp B U t:=by rw [mul_neg,dAmp_cancel Q B U ht.2]
  rw [E];unfold growTail;push_cast;ring
theorem envlE_d {Q:ℝ} (h:0<Q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (envlE Q h) ((speed (narrow Q h) t:ℂ)*envPrimeE Q h t) t:=by
  let B:=narrow Q h
  let U:=ingoingE Q h
  have J:=growTail_d h B U ht
  have F:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  have N:HasDerivAt (fun x=>tail (amp B U) x-growTail Q B U x)
      (-(2*(Q:ℂ)*(speed B t:ℂ))*growTail Q B U t) t:=by
    apply (F.sub J).congr_deriv;ring
  have Z:=((N.div_const (2*(Q:ℂ))).const_add 1)
  have Z':HasDerivAt (fun x=>1+scatterE Q B U x) ((speed B t:ℂ)*envPrimeE Q h t) t:=by
    apply Z.congr_deriv
    unfold envPrimeE;change _=(speed B t:ℂ)*(-growTail Q B U t)
    field_simp [ofReal_ne_zero.mpr h.ne'] <;>ring
  apply Z'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact ingoingE_law h (Ioo_subset_Icc_self hx)
theorem envPrimeE_d {Q:ℝ} (h:0<Q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (envPrimeE Q h) ((speed (narrow Q h) t:ℂ)*((pot (rad (narrow Q h) t):ℂ)*envlE Q h t+2*(Q:ℂ)*envPrimeE Q h t)) t:=by
  let B:=narrow Q h
  let U:=ingoingE Q h
  apply (growTail_d h B U ht).neg.congr_deriv
  unfold envPrimeE envlE amp
  change _=(speed B t:ℂ)*((pot (rad B t):ℂ)*extn U t+2*(Q:ℂ)*(-growTail Q B U t))
  rw [density_optical B ht];unfold speed;push_cast;ring
def halfD (Q:ℝ) (B:Band) (t:ℝ):ℝ:=Real.exp (-Q*T (rad B t))
theorem halfD_d (Q:ℝ) (B:Band) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>(halfD Q B x:ℂ)) ((-(Q:ℂ)*(speed B t:ℂ))*(halfD Q B t:ℂ)) t:=by
  have s:=rad_interior B ht.2
  have D:=((dT ⟨by linarith [s.1],s.2⟩).comp t (rad_deriv B ht)).const_mul (-Q)
  apply (D.exp.ofReal_comp).congr_deriv
  unfold halfD speed;simp only [Function.comp_apply];push_cast;ring
def waveE (Q:ℝ) (h:0<Q) (t:ℝ):ℂ:=(halfD Q (narrow Q h) t:ℂ)*envlE Q h t
def momentumE (Q:ℝ) (h:0<Q) (t:ℝ):ℂ:=
  (halfD Q (narrow Q h) t:ℂ)*(-(Q:ℂ)*envlE Q h t+envPrimeE Q h t)
theorem waveE_d {Q:ℝ} (h:0<Q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (waveE Q h) ((speed (narrow Q h) t:ℂ)*momentumE Q h t) t:=by
  apply ((halfD_d Q (narrow Q h) ht).mul (envlE_d h ht)).congr_deriv
  unfold momentumE;ring
theorem momentumE_d {Q:ℝ} (h:0<Q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (momentumE Q h) ((speed (narrow Q h) t:ℂ)*((pot (rad (narrow Q h) t):ℂ)+(Q:ℂ)^2)*waveE Q h t) t:=by
  apply ((halfD_d Q (narrow Q h) ht).mul (((envlE_d h ht).const_mul (-(Q:ℂ))).add (envPrimeE_d h ht))).congr_deriv
  unfold waveE;simp only [Pi.add_apply,Pi.mul_apply];ring
theorem regularE_norm {Q:ℝ} (h:0<Q) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖waveE Q h t‖≤halfD Q (narrow Q h) t*‖ingoingE Q h‖ ∧
    ‖momentumE Q h t‖≤halfD Q (narrow Q h) t*(Q*‖ingoingE Q h‖+cap (narrow Q h) (ingoingE Q h)):=by
  let B:=narrow Q h
  let U:=ingoingE Q h
  have E:‖envlE Q h t‖≤‖U‖:=U.norm_coe_le_norm (AdS5CFT4.Gauge.ShearVolterra.clip t)
  have P:‖envPrimeE Q h t‖≤cap B U:=by
    unfold envPrimeE;rw [norm_neg]
    exact (growTail_bound h B U ht).trans (mul_le_of_le_one_right (cap_nonneg B U) (by linarith [ht.1]))
  have k:0≤halfD Q B t:=(Real.exp_pos _).le
  constructor
  · unfold waveE;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
    exact mul_le_mul_of_nonneg_left E k
  · unfold momentumE;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
    apply mul_le_mul_of_nonneg_left _ k
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact add_le_add (mul_le_mul_of_nonneg_left E h.le) P
#print axioms waveE_d
#print axioms momentumE_d
#print axioms regularE_norm
end AdS5CFT4.Gauge.ShearSpectral.Euclidean


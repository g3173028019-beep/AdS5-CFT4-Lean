import AdS5CFT4.Gauge.ShearComplexJostMode
import AdS5CFT4.Gauge.ShearRealJostEquation
/-! Differentiate the genuinely damped complex Volterra state, obtaining
the original optical Schrödinger row with potential V+q². The
horizon-decaying norm is controlled by Re q>0. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont)
open scoped Topology
theorem growC_d (q:ℂ) (B:Band) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (growC q B) ((2*q*(speed B t:ℂ))*growC q B t) t:=by
  have s:=rad_interior B ht.2
  have D:=((dT ⟨by linarith [s.1],s.2⟩).comp t (rad_deriv B ht)).ofReal_comp.const_mul (2*q)
  apply D.cexp.congr_deriv
  unfold growC speed;simp only [Function.comp_apply];push_cast;ring
def envlC (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:=extn (ingoingC q h) t
def envPrimeC (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:= -growTailC q (cBand q h) (ingoingC q h) t
theorem dAmpC_cancel (q:ℂ) (B:Band) (U:S) {t:ℝ} (h:t<1):
    growC q B t*dAmpC q B U t=amp B U t:=by unfold dAmpC;rw [←mul_assoc,kernelC_diagonal q B h,one_mul]
theorem growTailC_d {q:ℂ} (h:0<q.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (growTailC q B U) ((2*q*(speed B t:ℂ))*growTailC q B U t-amp B U t) t:=by
  have J:=tail_d (dAmpC_measurable q B U) (dAmpC_bound h B U) (dAmpC_contAt ht.2 q B U)
  apply ((growC_d q B ht).mul J).congr_deriv
  have E:growC q B t*(-dAmpC q B U t)= -amp B U t:=by rw [mul_neg,dAmpC_cancel q B U ht.2]
  rw [E];unfold growTailC;ring
theorem envlC_d {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (envlC q h) ((speed (cBand q h) t:ℂ)*envPrimeC q h t) t:=by
  let B:=cBand q h
  let U:=ingoingC q h
  have J:=growTailC_d h B U ht
  have F:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  have N:HasDerivAt (fun x=>tail (amp B U) x-growTailC q B U x)
      (-(2*q*(speed B t:ℂ))*growTailC q B U t) t:=by
    apply (F.sub J).congr_deriv;ring
  have Z:=((N.div_const (2*q)).const_add 1)
  have Z':HasDerivAt (fun x=>1+scatterC q B U x) ((speed B t:ℂ)*envPrimeC q h t) t:=by
    apply Z.congr_deriv
    unfold envPrimeC;change _=(speed B t:ℂ)*(-growTailC q B U t)
    field_simp [q_ne h] <;>ring
  apply Z'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact ingoingC_law h (Ioo_subset_Icc_self hx)
theorem envPrimeC_d {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (envPrimeC q h) ((speed (cBand q h) t:ℂ)*((pot (rad (cBand q h) t):ℂ)*envlC q h t+2*q*envPrimeC q h t)) t:=by
  let B:=cBand q h
  let U:=ingoingC q h
  apply (growTailC_d h B U ht).neg.congr_deriv
  unfold envPrimeC envlC amp
  change _=(speed B t:ℂ)*((pot (rad B t):ℂ)*extn U t+2*q*(-growTailC q B U t))
  rw [density_optical B ht];unfold speed;push_cast;ring
def halfDC (q:ℂ) (B:Band) (t:ℝ):ℂ:=Complex.exp (-q*(T (rad B t):ℂ))
theorem halfDC_norm (q:ℂ) (B:Band) (t:ℝ):‖halfDC q B t‖=Real.exp (-q.re*T (rad B t)):=by
  unfold halfDC;rw [Complex.norm_exp];congr 1;simp [Complex.mul_re]
theorem halfDC_d (q:ℂ) (B:Band) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (halfDC q B) ((-q*(speed B t:ℂ))*halfDC q B t) t:=by
  have s:=rad_interior B ht.2
  have D:=((dT ⟨by linarith [s.1],s.2⟩).comp t (rad_deriv B ht)).ofReal_comp.const_mul (-q)
  apply D.cexp.congr_deriv
  unfold halfDC speed;simp only [Function.comp_apply];push_cast;ring
def waveC (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:=halfDC q (cBand q h) t*envlC q h t
def momentumC (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:=
  halfDC q (cBand q h) t*(-q*envlC q h t+envPrimeC q h t)
theorem waveC_d {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (waveC q h) ((speed (cBand q h) t:ℂ)*momentumC q h t) t:=by
  apply ((halfDC_d q (cBand q h) ht).mul (envlC_d h ht)).congr_deriv
  unfold momentumC;ring
theorem momentumC_d {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (momentumC q h) ((speed (cBand q h) t:ℂ)*((pot (rad (cBand q h) t):ℂ)+q^2)*waveC q h t) t:=by
  apply ((halfDC_d q (cBand q h) ht).mul (((envlC_d h ht).const_mul (-q)).add (envPrimeC_d h ht))).congr_deriv
  unfold waveC;simp only [Pi.add_apply];ring
theorem regularC_norm {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖waveC q h t‖≤‖halfDC q (cBand q h) t‖*‖ingoingC q h‖ ∧
    ‖momentumC q h t‖≤‖halfDC q (cBand q h) t‖*(‖q‖*‖ingoingC q h‖+cap (cBand q h) (ingoingC q h)):=by
  let B:=cBand q h
  let U:=ingoingC q h
  have E:‖envlC q h t‖≤‖U‖:=U.norm_coe_le_norm (AdS5CFT4.Gauge.ShearVolterra.clip t)
  have P:‖envPrimeC q h t‖≤cap B U:=by
    unfold envPrimeC;rw [norm_neg]
    exact (growTailC_bound h B U ht).trans (mul_le_of_le_one_right (cap_nonneg B U) (by linarith [ht.1]))
  constructor
  · unfold waveC;rw [norm_mul];exact mul_le_mul_of_nonneg_left E (norm_nonneg _)
  · unfold momentumC;rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_add_le _ _).trans;rw [norm_mul,norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left E (norm_nonneg _)) P
#print axioms waveC_d
#print axioms momentumC_d
#print axioms regularC_norm
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped


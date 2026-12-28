import AdS5CFT4.Gauge.TensorMomentumJostOperator
import AdS5CFT4.Gauge.ShearComplexJostEquation
/-! The actual nonzero-momentum horizon mode returned by the contraction
satisfies the original optical tensor rows after differentiating the
bounded tail integral. The future-ingoing coefficient is exactly one. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open scoped Topology
theorem weighted_amp (k:ℝ) (B:Band) (U:S) {t:ℝ} (p:t∈Icc (0:ℝ) 1):
    amp B (weightMap k B*U) t=(tensorDensity k B t:ℂ)*extn U t:=by
  let x:Seg:=⟨t,p⟩
  unfold amp
  rw [show t=(x:ℝ) from rfl,ext_val,ext_val]
  change (dens B t:ℂ)*((weightRatio k B t:ℂ)*U x)=(tensorDensity k B t:ℂ)*U x
  unfold weightRatio
  push_cast
  field_simp [ofReal_ne_zero.mpr (density_strict B t).ne']
def kEnv (k:ℝ) (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:=extn (tensorMode k q h) t
def kPrime (k:ℝ) (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:= -growTailC q (narrowK k q h)
    (weightMap k (narrowK k q h)*tensorMode k q h) t
theorem kEnv_d (k:ℝ) {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kEnv k q h) ((speed (narrowK k q h) t:ℂ)*kPrime k q h t) t:=by
  let B:=narrowK k q h
  let U:=weightMap k B*tensorMode k q h
  have J:=growTailC_d h B U ht
  have F:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  have N:HasDerivAt (fun x=>tail (amp B U) x-growTailC q B U x)
      (-(2*q*(speed B t:ℂ))*growTailC q B U t) t:=by
    apply (F.sub J).congr_deriv;ring
  have Z:=((N.div_const (2*q)).const_add 1)
  have Z':HasDerivAt (fun x=>1+scatterC q B U x) ((speed B t:ℂ)*kPrime k q h t) t:=by
    apply Z.congr_deriv
    unfold kPrime;change _=(speed B t:ℂ)*(-growTailC q B U t)
    field_simp [q_ne h] <;>ring
  apply Z'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact tensor_mode_law h k (Ioo_subset_Icc_self hx)
theorem kPrime_d (k:ℝ) {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kPrime k q h) ((speed (narrowK k q h) t:ℂ)*
      ((tensorV k (rad (narrowK k q h) t):ℂ)*kEnv k q h t+2*q*kPrime k q h t)) t:=by
  let B:=narrowK k q h
  let U:=tensorMode k q h
  apply (growTailC_d h B (weightMap k B*U) ht).neg.congr_deriv
  rw [weighted_amp k B U (Ioo_subset_Icc_self ht),tensor_density_exact k B ht]
  unfold kPrime kEnv
  change _=(speed B t:ℂ)*((tensorV k (rad B t):ℂ)*extn U t+2*q*(-growTailC q B (weightMap k B*U) t))
  push_cast;ring
def kWave (k:ℝ) (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:=halfDC q (narrowK k q h) t*kEnv k q h t
def kMomentum (k:ℝ) (q:ℂ) (h:0<q.re) (t:ℝ):ℂ:=
  halfDC q (narrowK k q h) t*(-q*kEnv k q h t+kPrime k q h t)
theorem kWave_d (k:ℝ) {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kWave k q h) ((speed (narrowK k q h) t:ℂ)*kMomentum k q h t) t:=by
  apply ((halfDC_d q (narrowK k q h) ht).mul (kEnv_d k h ht)).congr_deriv
  unfold kMomentum;ring
theorem kMomentum_d (k:ℝ) {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kMomentum k q h) ((speed (narrowK k q h) t:ℂ)*
      ((tensorV k (rad (narrowK k q h) t):ℂ)+q^2)*kWave k q h t) t:=by
  apply ((halfDC_d q (narrowK k q h) ht).mul (((kEnv_d k h ht).const_mul (-q)).add (kPrime_d k h ht))).congr_deriv
  unfold kWave;simp only [Pi.add_apply];ring
theorem kMode_horizon (k:ℝ) {q:ℂ} (h:0<q.re):kEnv k q h 1=1:=by
  have L:=tensor_mode_law h k (show (1:ℝ)∈Icc 0 1 by norm_num)
  unfold scatterC growTailC at L
  simpa only [kEnv,tail_end,mul_zero,sub_zero,zero_div,add_zero] using L
theorem kCanonical_row (k:ℝ) {q:ℂ} (h:0<q.re) {t:ℝ} (p:t∈Ioo (0:ℝ) 1):
    let B:=narrowK k q h
    let F:=fromOptical B (kWave k q h) (kMomentum k q h)
    HasDerivAt F ((width B:ℝ)•canonicalRow q k (rad B t) (F t)) t:=
  transform_optical_tensor k _ _ _ p (kWave_d k h p) (kMomentum_d k h p)
#print axioms kMomentum_d
#print axioms kMode_horizon
#print axioms kCanonical_row
end AdS5CFT4.Gauge.TensorMomentum


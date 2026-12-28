import AdS5CFT4.Gauge.TensorMomentumFixedOperator
import AdS5CFT4.Gauge.TensorMomentumJostEquation
/-! Arbitrary fixed-band genuine weighted horizon mode solves the
original finite-k optical and canonical rows. The shared differentiated
tail integral and the already checked physical tensor transform are reused. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology
structure KFixedJost (k:ℝ) (q:ℂ) where
  pos:0<q.re
  band:Band
  U:S
  law:∀t∈Icc (0:ℝ) 1,extn U t=1+scatterC q band (weightMap k band*U) t
def kFixedEnv {k:ℝ} {q:ℂ} (J:KFixedJost k q) (t:ℝ):ℂ:=extn J.U t
def kFixedPrime {k:ℝ} {q:ℂ} (J:KFixedJost k q) (t:ℝ):ℂ:= -growTailC q J.band (weightMap k J.band*J.U) t
theorem kFixedEnv_d {k:ℝ} {q:ℂ} (M:KFixedJost k q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kFixedEnv M) ((speed M.band t:ℂ)*kFixedPrime M t) t:=by
  let B:=M.band
  let U:=weightMap k B*M.U
  have J:=growTailC_d M.pos B U ht
  have F:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  have N:HasDerivAt (fun x=>tail (amp B U) x-growTailC q B U x)
      (-(2*q*(speed B t:ℂ))*growTailC q B U t) t:=by
    apply (F.sub J).congr_deriv;ring
  have Z:=((N.div_const (2*q)).const_add 1)
  have Z':HasDerivAt (fun x=>1+scatterC q B U x) ((speed B t:ℂ)*kFixedPrime M t) t:=by
    apply Z.congr_deriv
    unfold kFixedPrime;change _=(speed B t:ℂ)*(-growTailC q B U t)
    field_simp [q_ne M.pos] <;>ring
  apply Z'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact M.law x (Ioo_subset_Icc_self hx)
theorem kFixedPrime_d {k:ℝ} {q:ℂ} (M:KFixedJost k q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kFixedPrime M) ((speed M.band t:ℂ)*
      ((tensorV k (rad M.band t):ℂ)*kFixedEnv M t+2*q*kFixedPrime M t)) t:=by
  let B:=M.band
  let U:=M.U
  apply (growTailC_d M.pos B (weightMap k B*U) ht).neg.congr_deriv
  rw [weighted_amp k B U (Ioo_subset_Icc_self ht),tensor_density_exact k B ht]
  unfold kFixedPrime kFixedEnv
  change _=(speed B t:ℂ)*((tensorV k (rad B t):ℂ)*extn U t+2*q*(-growTailC q B (weightMap k B*U) t))
  push_cast;ring
def kFixedWave {k:ℝ} {q:ℂ} (M:KFixedJost k q) (t:ℝ):ℂ:=halfDC q M.band t*kFixedEnv M t
def kFixedMomentum {k:ℝ} {q:ℂ} (M:KFixedJost k q) (t:ℝ):ℂ:=
  halfDC q M.band t*(-q*kFixedEnv M t+kFixedPrime M t)
theorem kFixedWave_d {k:ℝ} {q:ℂ} (M:KFixedJost k q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kFixedWave M) ((speed M.band t:ℂ)*kFixedMomentum M t) t:=by
  apply ((halfDC_d q M.band ht).mul (kFixedEnv_d M ht)).congr_deriv
  unfold kFixedMomentum;ring
theorem kFixedMomentum_d {k:ℝ} {q:ℂ} (M:KFixedJost k q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kFixedMomentum M) ((speed M.band t:ℂ)*((tensorV k (rad M.band t):ℂ)+q^2)*kFixedWave M t) t:=by
  apply ((halfDC_d q M.band ht).mul (((kFixedEnv_d M ht).const_mul (-q)).add (kFixedPrime_d M ht))).congr_deriv
  unfold kFixedWave;simp only [Pi.add_apply];ring
def kFixedHorPair {k:ℝ} {q:ℂ} (M:KFixedJost k q) (t:ℝ):UP:=
  fromOptical M.band (kFixedWave M) (kFixedMomentum M) t
theorem kFixedPair_d {k:ℝ} {q:ℂ} (M:KFixedJost k q) {t:ℝ} (p:t∈Ioo (0:ℝ) 1):
    HasDerivAt (kFixedHorPair M) ((width M.band:ℝ)•canonicalRow q k (rad M.band t) (kFixedHorPair M t)) t:=
  transform_optical_tensor k _ _ _ p (kFixedWave_d M p) (kFixedMomentum_d M p)
theorem kFixedEnv_tip {k:ℝ} {q:ℂ} (M:KFixedJost k q):kFixedEnv M 1=1:=by
  have L:=M.law 1 (by norm_num)
  unfold scatterC growTailC at L
  simpa only [kFixedEnv,tail_end,mul_zero,sub_zero,zero_div,add_zero] using L
#print axioms kFixedPair_d
#print axioms kFixedEnv_tip
end AdS5CFT4.Gauge.TensorMomentum

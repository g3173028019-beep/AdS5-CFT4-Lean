import AdS5CFT4.Gauge.TensorMomentumRealMode
import AdS5CFT4.Gauge.TensorMomentumJostEquation
/-! Differentiate the actual oscillatory finite-k horizon Volterra
law, retaining the independent physical k²f potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont)
open scoped Topology ComplexConjugate
def rkEnv (k ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=extn (realModeK k ω h) t
def rkPrime (k ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=
  -RealFrequency.phase (-2*ω) (narrowRealK k ω h) t*tail (osc (2*ω) (narrowRealK k ω h) (weightMap k (narrowRealK k ω h)*realModeK k ω h)) t
theorem rkEnv_d (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (rkEnv k ω h) ((speed (narrowRealK k ω h) t:ℂ)*rkPrime k ω h t) t:=by
  let B:=narrowRealK k ω h
  let U:=weightMap k B*realModeK k ω h
  have J:=tail_d (osc_measurable (2*ω) B U) (osc_bound (2*ω) B U) (osc_contAt ht.2 (2*ω) B U)
  have F:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  have P:=phase_d (-2*ω) B ht
  have cancel:=local_cancel ω B U t
  have N:HasDerivAt (fun x=>RealFrequency.phase (-2*ω) B x*tail (osc (2*ω) B U) x-tail (amp B U) x)
      ((-2*(ω:ℂ)*I*(speed B t:ℂ))*RealFrequency.phase (-2*ω) B t*tail (osc (2*ω) B U) t) t:=by
    apply ((P.mul J).sub F).congr_deriv
    have e:RealFrequency.phase (-2*ω) B t*(-osc (2*ω) B U t)= -amp B U t:=by rw [mul_neg,cancel]
    rw [e];unfold speed;push_cast;ring
  have n:2*(ω:ℂ)*I≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr h.ne')) I_ne_zero
  have Z:=((N.div_const (2*(ω:ℂ)*I)).const_add 1)
  have Z':HasDerivAt (fun x=>1+scatter ω B U x) ((speed B t:ℂ)*rkPrime k ω h t) t:=by
    apply Z.congr_deriv
    unfold rkPrime;change _= (speed B t:ℂ)*(-RealFrequency.phase (-2*ω) B t*tail (osc (2*ω) B U) t)
    field_simp [n,ofReal_ne_zero.mpr h.ne',I_ne_zero] <;>ring
  apply Z'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact realModeK_law k h (Ioo_subset_Icc_self hx)
theorem rkPrime_d (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (rkPrime k ω h) ((speed (narrowRealK k ω h) t:ℂ)*((tensorV k (rad (narrowRealK k ω h) t):ℂ)*rkEnv k ω h t-2*(ω:ℂ)*I*rkPrime k ω h t)) t:=by
  let B:=narrowRealK k ω h
  let U:=weightMap k B*realModeK k ω h
  have J:=tail_d (osc_measurable (2*ω) B U) (osc_bound (2*ω) B U) (osc_contAt ht.2 (2*ω) B U)
  have P:=phase_d (-2*ω) B ht
  have C:HasDerivAt (rkPrime k ω h) _
      t:=(P.neg.mul J)
  apply C.congr_deriv
  simp only [Pi.neg_apply]
  change -(((↑((-2*ω)*(width B/black (rad B t))):ℂ)*I*RealFrequency.phase (-2*ω) B t))*tail (osc (2*ω) B U) t+
      -RealFrequency.phase (-2*ω) B t*(-osc (2*ω) B U t)=_
  have e:-RealFrequency.phase (-2*ω) B t*(-osc (2*ω) B U t)=amp B U t:=by rw [neg_mul,mul_neg,local_cancel,neg_neg]
  rw [e]
  rw [weighted_amp k B (realModeK k ω h) (Ioo_subset_Icc_self ht),tensor_density_exact k B ht]
  unfold rkPrime rkEnv speed
  push_cast;ring
def rkWave (k ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=RealFrequency.phase ω (narrowRealK k ω h) t*rkEnv k ω h t
def rkMomentum (k ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=
  RealFrequency.phase ω (narrowRealK k ω h) t*(I*(ω:ℂ)*rkEnv k ω h t+rkPrime k ω h t)
theorem rkWave_d (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (rkWave k ω h) ((speed (narrowRealK k ω h) t:ℂ)*rkMomentum k ω h t) t:=by
  apply ((phase_d ω (narrowRealK k ω h) ht).mul (rkEnv_d k h ht)).congr_deriv
  unfold rkMomentum speed;push_cast;ring
theorem rkMomentum_d (k:ℝ) {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (rkMomentum k ω h) ((speed (narrowRealK k ω h) t:ℂ)*((tensorV k (rad (narrowRealK k ω h) t):ℂ)-(ω:ℂ)^2)*rkWave k ω h t) t:=by
  apply ((phase_d ω (narrowRealK k ω h) ht).mul (((rkEnv_d k h ht).const_mul (I*(ω:ℂ))).add (rkPrime_d k h ht))).congr_deriv
  unfold rkWave speed
  simp only [Pi.add_apply,Pi.mul_apply]
  push_cast;ring_nf;simp only [I_sq];ring
#print axioms rkWave_d
#print axioms rkMomentum_d
end AdS5CFT4.Gauge.TensorMomentum

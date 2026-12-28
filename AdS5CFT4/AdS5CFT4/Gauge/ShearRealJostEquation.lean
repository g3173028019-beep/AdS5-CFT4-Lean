import AdS5CFT4.Gauge.ShearRealJostMode
/-! The actual ingoing wave is differentiable and obeys the optical
Schrödinger equation, not just a named integral fixed point. Its momentum
is the optical derivative in the true tortoise metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont)
open scoped Topology ComplexConjugate
def speed (B:Band) (t:ℝ):ℝ:=width B/black (rad B t)
def envl (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=extn (ingoing ω h) t
def envPrime (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=
  -phase (-2*ω) (narrow ω h) t*tail (osc (2*ω) (narrow ω h) (ingoing ω h)) t
theorem phase_cancel (ω:ℝ) (B:Band) (t:ℝ):phase (-2*ω) B t*phase (2*ω) B t=1:=by
  rw [phase_mul,show -2*ω+2*ω=0 by ring,phase_zero]
theorem local_cancel (ω:ℝ) (B:Band) (U:S) (t:ℝ):
    phase (-2*ω) B t*osc (2*ω) B U t=amp B U t:=by
  unfold osc;rw [←mul_assoc,phase_cancel,one_mul]
theorem envl_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (envl ω h) ((speed (narrow ω h) t:ℂ)*envPrime ω h t) t:=by
  let B:=narrow ω h
  let U:=ingoing ω h
  have J:=tail_d (osc_measurable (2*ω) B U) (osc_bound (2*ω) B U) (osc_contAt ht.2 (2*ω) B U)
  have F:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  have P:=phase_d (-2*ω) B ht
  have cancel:=local_cancel ω B U t
  have N:HasDerivAt (fun x=>phase (-2*ω) B x*tail (osc (2*ω) B U) x-tail (amp B U) x)
      ((-2*(ω:ℂ)*I*(speed B t:ℂ))*phase (-2*ω) B t*tail (osc (2*ω) B U) t) t:=by
    apply ((P.mul J).sub F).congr_deriv
    have e:phase (-2*ω) B t*(-osc (2*ω) B U t)= -amp B U t:=by rw [mul_neg,cancel]
    rw [e];unfold speed;push_cast;ring
  have n:2*(ω:ℂ)*I≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr h.ne')) I_ne_zero
  have Z:=((N.div_const (2*(ω:ℂ)*I)).const_add 1)
  have Z':HasDerivAt (fun x=>1+scatter ω B U x) ((speed B t:ℂ)*envPrime ω h t) t:=by
    apply Z.congr_deriv
    unfold envPrime;change _= (speed B t:ℂ)*(-phase (-2*ω) B t*tail (osc (2*ω) B U) t)
    field_simp [n,ofReal_ne_zero.mpr h.ne',I_ne_zero] <;>ring
  apply Z'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact ingoing_law h (Ioo_subset_Icc_self hx)
theorem envPrime_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (envPrime ω h) ((speed (narrow ω h) t:ℂ)*((pot (rad (narrow ω h) t):ℂ)*envl ω h t-2*(ω:ℂ)*I*envPrime ω h t)) t:=by
  let B:=narrow ω h
  let U:=ingoing ω h
  have J:=tail_d (osc_measurable (2*ω) B U) (osc_bound (2*ω) B U) (osc_contAt ht.2 (2*ω) B U)
  have P:=phase_d (-2*ω) B ht
  have C:HasDerivAt (envPrime ω h) _
      t:=(P.neg.mul J)
  apply C.congr_deriv
  simp only [Pi.neg_apply]
  change -(((↑((-2*ω)*(width B/black (rad B t))):ℂ)*I*phase (-2*ω) B t))*tail (osc (2*ω) B U) t+
      -phase (-2*ω) B t*(-osc (2*ω) B U t)=_
  have e:-phase (-2*ω) B t*(-osc (2*ω) B U t)=amp B U t:=by rw [neg_mul,mul_neg,local_cancel,neg_neg]
  rw [e];unfold envPrime envl amp
  change _+(dens B t:ℂ)*extn U t=_
  rw [density_optical B ht];unfold speed;push_cast;ring
def wave (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=phase ω (narrow ω h) t*envl ω h t
def momentum (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=
  phase ω (narrow ω h) t*(I*(ω:ℂ)*envl ω h t+envPrime ω h t)
theorem wave_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (wave ω h) ((speed (narrow ω h) t:ℂ)*momentum ω h t) t:=by
  apply ((phase_d ω (narrow ω h) ht).mul (envl_d h ht)).congr_deriv
  unfold momentum speed;push_cast;ring
theorem momentum_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (momentum ω h) ((speed (narrow ω h) t:ℂ)*((pot (rad (narrow ω h) t):ℂ)-(ω:ℂ)^2)*wave ω h t) t:=by
  apply ((phase_d ω (narrow ω h) ht).mul (((envl_d h ht).const_mul (I*(ω:ℂ))).add (envPrime_d h ht))).congr_deriv
  unfold wave speed
  simp only [Pi.add_apply,Pi.mul_apply]
  push_cast;ring_nf;simp only [I_sq];ring
#print axioms envl_d
#print axioms envPrime_d
#print axioms wave_d
#print axioms momentum_d
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency


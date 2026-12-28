import AdS5CFT4.Gauge.TensorStaticMode
/-! Uniform genuine UV remainder for the static family. The exact
first-order horizon integral is separated from the actual finite-p
mode; the controlled remainder is O(p s³) near the UV boundary,
enough to justify the renormalized static current and its p derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open scoped Topology
def oneMode:S:=ContinuousMap.const _ 1
theorem inner_one {v:ℝ} (p:v∈Ioo (0:ℝ) 1):
    innerTail oneMode v=(((1/v^2-1)/2:ℝ):ℂ):=by
  unfold innerTail
  have E:(∫t in v..1,innerFn oneMode t)=(∫t in v..1,((1/t^3:ℝ):ℂ)):=by
    apply intervalIntegral.integral_congr
    intro t ht
    unfold innerFn extn oneMode
    push_cast;rfl
  rw [E,intervalIntegral.integral_ofReal,inverse_cube_int p.1 p.2.le]
theorem density_one {v:ℝ} (p:v∈Ioo (0:ℝ) 1):
    staticDensity oneMode v=(v/(2*(1+v^2)):ℝ):=by
  unfold staticDensity;rw [if_pos p,inner_one p,←Complex.ofReal_mul]
  congr 1
  have f:black v=(1-v^2)*(1+v^2):=by unfold black;ring
  have G:1-v^2≠0:=by have h:=pow_lt_one₀ p.1.le p.2 (by norm_num:2≠0);linarith
  rw [f];field_simp [p.1.ne',G,show 1+v^2≠0 by positivity] <;>ring
def modeError (p:ℝ):S:=staticMode p-oneMode
theorem modeError_point {p:ℝ} (h:p∈Icc (0:ℝ) 1) {s:ℝ} (hs:s∈Icc (0:ℝ) 1):
    ‖extn (modeError p) s‖≤p*s^2/2:=static_field_small h hs
theorem error_inner_bound {p:ℝ} (h:p∈Icc (0:ℝ) 1) {v:ℝ} (q:v∈Ioo (0:ℝ) 1):
    ‖innerTail (modeError p) v‖≤p/(2*v):=by
  have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=v) (b:=1) (f:=innerFn (modeError p))
    (C:=p/(2*v)) (fun t ht=>by
      rw [uIoc_of_le q.2.le] at ht
      have t0:0<t:=q.1.trans ht.1
      unfold innerFn;rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos t0]
      calc _≤(p*t^2/2)/t^3:=div_le_div_of_nonneg_right (modeError_point h ⟨t0.le,ht.2⟩) (by positivity)
        _=p/(2*t):=by field_simp [t0.ne'] <;>ring
        _≤p/(2*v):=div_le_div_of_nonneg_left h.1 (mul_pos (by norm_num) q.1) (by linarith [ht.1]))
  rw [abs_of_nonneg (sub_nonneg.mpr q.2.le)] at A
  exact A.trans (mul_le_of_le_one_right (div_nonneg h.1 (by positivity [q.1.le])) (by linarith [q.1]))
theorem density_error_bound {p:ℝ} (h:p∈Icc (0:ℝ) 1) {v:ℝ} (q:v∈Ioo (0:ℝ) 1) (hv:v≤1/2):
    ‖staticDensity (modeError p) v‖≤p*v^2:=by
  have f:=bpos ⟨q.1.le,q.2⟩
  have v4:v^4≤(1/2:ℝ)^4:=pow_le_pow_left₀ q.1.le hv _
  have f2:1/2≤black v:=by unfold black;linarith
  unfold staticDensity;rw [if_pos q,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg q.1.le _) f.le)]
  refine (mul_le_mul_of_nonneg_left (error_inner_bound h q) (div_nonneg (pow_nonneg q.1.le _) f.le)).trans ?_
  calc _=p*v^2/(2*black v):=by field_simp [q.1.ne',f.ne'] <;>ring
    _≤p*v^2:=by exact div_le_self (mul_nonneg h.1 (sq_nonneg v)) (by linarith)
theorem density_difference {p:ℝ} (h:p∈Icc (0:ℝ) 1) {v:ℝ} (q:v∈Icc (0:ℝ) (1/2)):
    ‖staticDensity (staticMode p) v-(v:ℂ)/2‖≤2*v^2:=by
  by_cases z:v=0
  · subst v;simp [staticDensity]
  · have v0:0<v:=lt_of_le_of_ne q.1 (Ne.symm z)
    have V:v∈Ioo (0:ℝ) 1:=⟨v0,by linarith [q.2]⟩
    have A:staticMode p=modeError p+oneMode:=by unfold modeError;abel
    have O:staticDensity (staticMode p) v-(v:ℂ)/2=
        staticDensity (modeError p) v+(staticDensity oneMode v-(v:ℂ)/2):=by
      have D:staticDensity (staticMode p) v=staticDensity (modeError p) v+staticDensity oneMode v:=by rw [A,staticDensity_add]
      rw [D];ring
    have nzC:1+(v:ℂ)^2≠0:=by exact_mod_cast (show 1+v^2≠0 by positivity)
    have Z:staticDensity oneMode v-(v:ℂ)/2=(-v^3/(2*(1+v^2)):ℝ):=by
      rw [density_one V];push_cast;field_simp [nzC] <;>ring
    rw [O]
    have B:‖staticDensity oneMode v-(v:ℂ)/2‖≤v^2:=by
      rw [Z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg v0.le _)) (by positivity))]
      have T: v^3/(2*(1+v^2))≤v^2:=by
        apply (div_le_iff₀ (by positivity:0<2*(1+v^2))).mpr
        nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr (show v≤1 by linarith [q.2]))]
      simpa only [neg_div,neg_neg] using T
    exact (norm_add_le _ _).trans ((add_le_add (density_error_bound h V q.2) B).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg v)]))
theorem field_remainder_small {p:ℝ} (h:p∈Icc (0:ℝ) 1) {s:ℝ} (hs:s∈Icc (0:ℝ) (1/2)):
    ‖staticField p s-1+(p:ℂ)*(s:ℂ)^2/4‖≤p*s^3:=by
  have C:IntervalIntegrable (fun t:ℝ=>staticDensity (staticMode p) t-(t:ℂ)/2) volume 0 s:=
    (bounded_interval (staticDensity_meas _) (density_bound _) ..).sub ((Complex.continuous_ofReal.div_const _).intervalIntegrable ..)
  have H:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun t:ℝ=>staticDensity (staticMode p) t-(t:ℂ)/2) hs.1
    (g:=fun t:ℝ=>2*t^2) (Filter.Eventually.of_forall fun t ht=>density_difference h ⟨ht.1.le,ht.2.trans hs.2⟩)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable ..)
  have I:(∫t in (0:ℝ)..s,(t:ℂ)/2)=(s:ℂ)^2/4:=by
    have E:(∫t in (0:ℝ)..s,t/2:ℝ)=s^2/4:=by
      rw [intervalIntegral.integral_div,integral_id];ring
    have W:(∫t in (0:ℝ)..s,(t:ℂ)/2)=((∫t in (0:ℝ)..s,t/2:ℝ):ℂ):=by
      rw [←intervalIntegral.integral_ofReal];congr 1;funext t;push_cast;rfl
    rw [W,E];push_cast;rfl
  rw [intervalIntegral.integral_sub (bounded_interval (staticDensity_meas _) (density_bound _) ..) ((Complex.continuous_ofReal.div_const _).intervalIntegrable ..),I,
    intervalIntegral.integral_const_mul,integral_pow] at H
  have A:‖accumulated (staticMode p) s-(s:ℂ)^2/4‖≤s^3:=by
    unfold accumulated
    exact H.trans (by nlinarith [pow_nonneg hs.1 3])
  rw [field_law h ⟨hs.1,by linarith [hs.2]⟩,show 1-(p:ℂ)*accumulated (staticMode p) s-1+(p:ℂ)*(s:ℂ)^2/4=
    -(p:ℂ)*(accumulated (staticMode p) s-(s:ℂ)^2/4) by ring,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left A h.1
#print axioms field_remainder_small
end AdS5CFT4.Gauge.TensorMomentum.Static

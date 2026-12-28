import AdS5CFT4.Gauge.RNVectorUVBound

/-! # Integrable remainder after the logarithmic current counterterm
Uniform L¹ domination is established on the physical closed exterior
for sufficiently small complex frequency. It is what permits a genuine
zero-frequency boundary-current limit after removing the UV regulator. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory
open BulkSound (S extn ext_cont ext_val)
open ShearVolterra (Seg)
open scoped Topology
def j (p:Params) (x:ℝ):=x*(-2*beta p+(beta p^2+1+p.k)*x^2-p.k*x^4)
def jMap (p:Params):C(Seg,ℝ):=⟨fun x=>j p x,by unfold j;fun_prop⟩
def rem (p:Params) (l:ℂ) (x:ℝ):=(extn (wtS p l) x-extn (slope p l) 0)/(x:ℂ)
def major (p:Params) (t:ℝ):=4*‖jMap p‖+5+2*|Real.log t|
theorem j_eq (p:Params) (x:ℝ):x*j p x=U p x^2-h p x:=by unfold j U h;ring
theorem h_half (p:Params) {x:ℝ} (p0:0≤x) (ph:x≤1/2):1/2≤h p x:=by
  have x4:x^4≤(1/2:ℝ)^4:=pow_le_pow_left₀ p0 ph 4
  have n:(1+p.k)*x^4≤3*((1/2:ℝ)^4):=mul_le_mul (by linarith [p.hi]) x4 (by positivity) (by norm_num)
  unfold h;nlinarith [mul_nonneg p.lo (pow_nonneg p0 6)]
theorem rem_eq (p:Params) {l:ℂ} (hg:good p l) {x:ℝ} (px:0<x) (x1:x<1):
    rem p l x=l*((j p x:ℂ)*Y p l x/(h p x:ℂ)+(Y p l x-Y p l 0)/(x:ℂ)-Z p l x/(h p x:ℂ)):=by
  let v:Seg:=⟨x,px.le,x1.le⟩
  obtain ⟨_,B,hc⟩:=exterior p v.property
  have dh:(h p x:ℂ)≠0:=ofReal_ne_zero.mpr (hc ▸ mul_pos (by linarith) B).ne'
  have dx:(x:ℂ)≠0:=ofReal_ne_zero.mpr px.ne'
  have e:=radial p hg v px
  have jj:(x:ℂ)*(j p x:ℂ)=(U p x:ℂ)^2-(h p x:ℂ):=by exact_mod_cast j_eq p x
  unfold rem;rw [slope_UV p hg]
  change (extn (wtS p l) (v:ℝ)-_)/_=_
  rw [ext_val];change ((U p x:ℂ)^2*slope p l v-_)/_=_
  rw [ext_val] at e;dsimp only [v] at e
  field_simp [dh,dx];linear_combination e-l*Y p l x*jj

theorem rem_bound (p:Params) {l:ℂ} (hg:good p l) (hl:‖l‖≤1) (hs:‖slope p l‖≤1)
    {x:ℝ} (hx:x∈Ioc 0 1):‖rem p l x‖≤major p x:=by
  let v:Seg:=⟨x,hx.1.le,hx.2⟩
  have n:0≤‖jMap p‖:=norm_nonneg _
  have wy:=Y_bound p l v.property hs
  have zn:=Z_bound p l hx.1 hx.2 hs
  unfold major
  by_cases small:x≤1/2
  · have x1:x<1:=by linarith
    have hH:=h_half p hx.1.le small;have hp:0<h p x:=by linarith
    have jn:|j p x|≤‖jMap p‖:=(jMap p).norm_coe_le_norm v
    have jY:‖(j p x:ℂ)*Y p l x/(h p x:ℂ)‖≤4*‖jMap p‖:=by
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
      nlinarith [mul_le_mul jn wy.1 (norm_nonneg _) n,mul_le_mul_of_nonneg_right hH n]
    have yd:‖(Y p l x-Y p l 0)/(x:ℂ)‖≤1:=by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1,div_le_one hx.1];exact wy.2
    have z:‖Z p l x/(h p x:ℂ)‖≤2*(1+|Real.log x|):=by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
      nlinarith [neg_le_abs (Real.log x),mul_le_mul_of_nonneg_right hH (by positivity:0≤1+|Real.log x|)]
    rw [rem_eq p hg hx.1 x1,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hl).trans
    apply (norm_sub_le ..).trans;apply (add_le_add (norm_add_le ..) le_rfl).trans
    linarith
  · have z:‖extn (slope p l) 0‖≤1:=((slope p l).norm_coe_le_norm _).trans hs
    have m:=wt_bound p l x v.property hs
    rw [rem,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1,div_le_iff₀ hx.1]
    apply (norm_sub_le _ _).trans
    have P:0≤4*‖jMap p‖+2*|Real.log x|:=by positivity
    nlinarith [mul_nonneg P hx.1.le]

theorem major_int (p:Params):IntervalIntegrable (major p) volume 0 1:=by
  have h:IntervalIntegrable Real.log volume (0:ℝ) 1:=intervalIntegral.intervalIntegrable_log'
  exact intervalIntegrable_const.add (h.abs.const_mul 2)
theorem remainder_int (p:Params) {l:ℂ} (hg:good p l) (hl:‖l‖≤1) (hs:‖slope p l‖≤1):
    IntervalIntegrable (rem p l) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have m:Measurable (rem p l):=by unfold rem;exact ((ext_cont _).measurable.sub measurable_const).div continuous_ofReal.measurable
  exact (major_int p).1.mono' m.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono (fun _ hx=>rem_bound p hg hl hs hx))
#print axioms rem_bound
#print axioms remainder_int
end AdS5CFT4.Gauge.RNVector.Hot

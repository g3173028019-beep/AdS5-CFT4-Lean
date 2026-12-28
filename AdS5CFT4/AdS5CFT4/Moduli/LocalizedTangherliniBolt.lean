import AdS5CFT4.Moduli.LocalizedTangherliniThermo
/-! The flat ten-dimensional comparator has its Euclidean bolt circle
fixed by the
genuine near-bolt proper radius. No 5d or AdS asymptotic temperature
is inserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Filter Set
open scoped Topology Interval

def boltR(H s:ℝ):ℝ:=H+s^2
def boltQ(H s:ℝ):ℝ:=
  let r:=boltR H s
  (r^6+r^5*H+r^4*H^2+r^3*H^3+r^2*H^4+r*H^5+H^6)/r^7

theorem boltQ_pos {H:ℝ}(hp:0<H)(s:ℝ):0<boltQ H s:=by unfold boltQ boltR;positivity
theorem boltQ_factor {H:ℝ}(hp:0<H)(s:ℝ):lapse H (boltR H s)=s^2*boltQ H s:=by
  have r:0<boltR H s:=by unfold boltR;positivity
  unfold lapse boltQ
  field_simp [r.ne']
  unfold boltR
  ring
theorem boltQ_origin {H:ℝ}(hp:0<H):boltQ H 0=7/H:=by
  unfold boltQ boltR
  simp
  field_simp [hp.ne'];ring
def boltProper(H s:ℝ):ℝ:=∫t in (0:ℝ)..s,sqrt ((2*t)^2/lapse H (boltR H t))
def boltCircle(H β s:ℝ):ℝ:=β*sqrt (lapse H (boltR H s))

theorem actual_bolt_cone {H:ℝ}(hp:0<H)(β:ℝ):
    Tendsto (fun s=>boltCircle H β s/boltProper H s) (𝓝[>]0) (𝓝 (β*7/(2*H))) :=by
  have q:Continuous (boltQ H):=by
    let num(s:ℝ):ℝ:=
      boltR H s^6+boltR H s^5*H+boltR H s^4*H^2+boltR H s^3*H^3+
        boltR H s^2*H^4+boltR H s*H^5+H^6
    let den(s:ℝ):ℝ:=boltR H s^7
    have cn:Continuous num:=by unfold num boltR;fun_prop
    have cd:Continuous den:=by unfold den boltR;fun_prop
    have hd:∀s:ℝ,den s≠0:=by intro s;unfold den boltR;positivity
    exact cn.div cd hd
  have p:=boltQ_pos hp
  have elem:Continuous (fun s=>2/sqrt (boltQ H s)):=
    continuous_const.div q.sqrt (fun s=>(sqrt_pos.mpr (p s)).ne')
  have hd:=(intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0) (elem.intervalIntegrable _ _)
    elem.aestronglyMeasurable.stronglyMeasurableAtFilter elem.continuousAt).tendsto_slope_zero_right
  have hr:Tendsto (fun s=>boltProper H s/s) (𝓝[>]0) (𝓝 (2/sqrt (boltQ H 0))) :=by
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0<s at hs
    have e:boltProper H s=∫t in (0:ℝ)..s,2/sqrt (boltQ H t):=by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le
      intro t ht
      dsimp only
      rw [boltQ_factor hp]
      apply (sqrt_eq_iff_eq_sq (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (p t).le))
        (div_nonneg (by norm_num : (0:ℝ)≤2) (sqrt_nonneg _))).mpr
      rw [div_pow,sq_sqrt (p t).le]
      field_simp [ht.1.ne',(p t).ne'] <;>ring
    simp [e,div_eq_inv_mul]
  have hz:2/sqrt (boltQ H 0)≠0:=by have :=p 0;positivity
  have he:=((tendsto_const_nhds (x:=β)).mul
    ((q.sqrt.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto).div hr hz
  have hl:β*sqrt (boltQ H 0)/(2/sqrt (boltQ H 0))=β*7/(2*H):=by
    rw [div_div_eq_mul_div,mul_assoc,←sq,sq_sqrt (p 0).le,boltQ_origin hp]
    ring
  rw [hl] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0<s at hs
  simp only [Pi.div_apply]
  rw [boltCircle,boltQ_factor hp,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  field_simp [hs.ne'] <;>ring
theorem actual_flat_period {H:ℝ}(hp:0<H)(β:ℝ):
    Tendsto (fun s=>boltCircle H β s/boltProper H s) (𝓝[>]0) (𝓝 (2*π))↔
      β=(temperature H)⁻¹:=by
  constructor
  · intro h
    have e:=tendsto_nhds_unique (actual_bolt_cone hp β) h
    unfold temperature
    field_simp [hp.ne',pi_ne_zero] at e ⊢
    linarith
  · rintro rfl
    convert actual_bolt_cone hp (temperature H)⁻¹ using 2
    unfold temperature
    field_simp [hp.ne',pi_ne_zero] <;>ring
#print axioms actual_flat_period
end AdS5CFT4.Moduli.Localized

import AdS5CFT4.Moduli.GlobalRNMatchedAction
/-! Independent Euclidean bolt readout of the nonextremal charged
temperature, strengthening the true Lorentzian nonaffinity result.
The proper radial distance is an actual positive interval integral. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set MeasureTheory
open scoped Topology Interval

def boltR(H s:ℝ):ℝ:=H+s^2
def boltQ(L H a s:ℝ):ℝ:=
    (boltR H s+H)/(boltR H s)^2*
      (1+((boltR H s)^2+H^2)/L^2-qSq a/(H^2*(boltR H s)^2))

theorem bolt_positive {L H a:ℝ}(Lp:0<L)(Hp:0<H)(h:0<horizonBracket L H a)(s:ℝ):
    0<boltQ L H a s:=by
  let r:=boltR H s
  have HR:H≤r:=by unfold r boltR;linarith [sq_nonneg s]
  have rp:=Hp.trans_le HR
  have H2:H^2≤r^2:=by nlinarith
  have q:0≤qSq a:=by unfold qSq;positivity
  have Q:qSq a/(H^2*r^2)≤qSq a/H^4:=by
    apply div_le_div_of_nonneg_left q (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left H2 (sq_nonneg H)]
  have S:2*H^2/L^2≤(r^2+H^2)/L^2:=div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
  change 0<(r+H)/r^2*(1+(r^2+H^2)/L^2-qSq a/(H^2*r^2))
  unfold horizonBracket at h
  exact mul_pos (by positivity) (by linarith)

theorem actual_bolt_factor {L H:ℝ}(Lp:0<L)(Hp:0<H)(a s:ℝ):
    lapse L (mass L H a) a (boltR H s)=s^2*boltQ L H a s:=by
  have rp:0<boltR H s:=by unfold boltR;positivity
  rw [actual_lapse_factor Lp Hp rp]
  unfold boltQ
  rw [show 1-H^2/(boltR H s)^2=s^2*(boltR H s+H)/(boltR H s)^2 by
    field_simp [rp.ne'];unfold boltR;ring ]
  ring

theorem bolt_value {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    boltQ L H a 0=2/H*horizonBracket L H a:=by
  unfold boltQ boltR horizonBracket
  simp
  field_simp [Lp.ne',Hp.ne'] <;>ring

theorem regular_electric_factor {H:ℝ}(Hp:0<H)(a s:ℝ):
    Charge.phi H a (boltR H s)=s^2*(a*(boltR H s+H)/(H^2*(boltR H s)^2)):=by
  have rp:0<boltR H s:=by unfold boltR;positivity
  unfold Charge.phi
  field_simp [Hp.ne',rp.ne']
  unfold boltR;ring

def properRadius(L H a s:ℝ):ℝ:=
    ∫t in (0:ℝ)..s,sqrt ((2*t)^2/lapse L (mass L H a) a (boltR H t))
def boltCircle(L H a β s:ℝ):ℝ:=β*sqrt (lapse L (mass L H a) a (boltR H s))

theorem actual_charged_cone {L H a:ℝ}(Lp:0<L)(Hp:0<H)
    (h:0<horizonBracket L H a)(β:ℝ):
    Tendsto (fun s=>boltCircle L H a β s/properRadius L H a s) (𝓝[>] 0)
      (𝓝 (2*Real.pi*β*temperature L H a)):=by
  have p:=bolt_positive Lp Hp h
  have hn(s:ℝ):0<boltR H s:=by unfold boltR;positivity
  have C:Continuous (boltQ L H a):=by
    unfold boltQ boltR
    fun_prop (disch:=intro x;first | exact Lp.ne' | positivity)
  have elem:Continuous (fun s:ℝ=>2/sqrt (boltQ L H a s)):=
    continuous_const.div C.sqrt (fun s=>(sqrt_pos.mpr (p s)).ne')
  have hd:=(intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0) (elem.intervalIntegrable _ _)
    elem.aestronglyMeasurable.stronglyMeasurableAtFilter elem.continuousAt).tendsto_slope_zero_right
  have hr:Tendsto (fun s=>properRadius L H a s/s) (𝓝[>] 0) (𝓝 (2/sqrt (boltQ L H a 0))):=by
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs:0<s)
    have e:properRadius L H a s=∫t in (0:ℝ)..s,2/sqrt (boltQ L H a t):=by
      unfold properRadius
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le
      intro t ht
      dsimp only
      rw [actual_bolt_factor Lp Hp a]
      have pp:=p t
      apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [div_pow,sq_sqrt (p t).le]
      field_simp [ht.1.ne',(p t).ne'] <;>ring
    simp [e,div_eq_inv_mul]
  have hz:2/sqrt (boltQ L H a 0)≠0:=div_ne_zero (by norm_num) (sqrt_pos.mpr (p 0)).ne'
  have T:=((tendsto_const_nhds (x:=β)).mul ((C.sqrt.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto).div hr hz
  have E:β*sqrt (boltQ L H a 0)/(2/sqrt (boltQ L H a 0))=2*Real.pi*β*temperature L H a:=by
    rw [div_div_eq_mul_div,mul_assoc,←sq,sq_sqrt (p 0).le,bolt_value Lp Hp a]
    unfold temperature
    field_simp [pi_ne_zero,Hp.ne'] <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs:0<s)
  simp only [Pi.div_apply]
  rw [boltCircle,actual_bolt_factor Lp Hp a,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  field_simp [hs.ne'] <;>ring

theorem regular_period {L H a:ℝ}(Lp:0<L)(Hp:0<H)(h:0<horizonBracket L H a)(β:ℝ):
    Tendsto (fun s=>boltCircle L H a β s/properRadius L H a s) (𝓝[>] 0) (𝓝 (2*Real.pi)) ↔
      β=(temperature L H a)⁻¹:=by
  have tp:0<temperature L H a:=div_pos h (by positivity)
  constructor
  · intro J
    have E:=tendsto_nhds_unique (actual_charged_cone Lp Hp h β) J
    rw [←one_div]
    apply (eq_div_iff tp.ne').mpr
    have F:(2*Real.pi)*(β*temperature L H a)=(2*Real.pi)*1:=by linarith
    exact mul_left_cancel₀ (by positivity : 2*Real.pi≠0) F
  · rintro rfl
    convert actual_charged_cone Lp Hp h (temperature L H a)⁻¹ using 2
    field_simp [tp.ne'] <;>ring

#print axioms regular_electric_factor
#print axioms actual_charged_cone
#print axioms regular_period
end AdS5CFT4.Moduli.Global.RN

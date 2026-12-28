import AdS5CFT4.SUSY.OTOCDiskCenter
/-! The true thermal strip metric gives the Schwarz differential
inequality, with the physical width β/2. The correlation's normalized
strip cap is a hypothesis, supplied separately by the measured trace
edge bounds and maximum principle. -/
noncomputable section
open Complex Set Metric
namespace AdS5CFT4.SUSY.OTOC
set_option backward.isDefEq.respectTransparency false

def centered(f:ℂ→ℂ)(β t:ℝ)(w:ℂ):ℂ:=
  diskCenter (f t) (f (stripChart β t w))

lemma centered_zero(f:ℂ→ℂ)(β t:ℝ):centered f β t 0=0:=by
  simp [centered,chart_zero,disk_center_self]

theorem actual_strip_derivative {β:ℝ}(hb:0<β)(f:ℂ→ℂ)
    (hf:Differentiable ℂ f)
    (hm:∀z:ℂ,|z.im|<β/4→‖f z‖≤1)
    (t:ℝ)(hft:‖f t‖<1):
    ‖deriv f t‖≤Real.pi/β*(1-‖f t‖^2):=by
  have D:DifferentiableOn ℂ (centered f β t) (ball 0 1):=by
    intro w hw
    have hw':‖w‖<1:=mem_ball_zero_iff.mp hw
    apply DifferentiableAt.differentiableWithinAt
    exact (disk_diff hft (hm _ (chart_im_bound hb t hw'))).comp w
      ((hf _).comp w (chart_diff β t hw'))
  have M:MapsTo (centered f β t) (ball 0 1) (closedBall (centered f β t 0) 1):=by
    intro w hw
    rw [centered_zero,mem_closedBall_zero_iff]
    exact disk_bound hft (hm _ (chart_im_bound hb t (mem_ball_zero_iff.mp hw)))
  have S:=Complex.norm_deriv_le_one_of_mapsTo_ball D M (by norm_num: (0:ℝ)<1)
  have G:=((hf (stripChart β t 0)).hasDerivAt).comp 0 (chart_deriv_zero β t)
  rw [chart_zero] at G
  have A:HasDerivAt (diskCenter (f t)) (((1-‖f t‖^2:ℝ):ℂ)⁻¹)
      ((f∘stripChart β t) 0):=by
    simpa only [Function.comp_apply,chart_zero] using disk_deriv hft
  have H:deriv (centered f β t) 0=
      (((1-‖f t‖^2:ℝ):ℂ)⁻¹)*(deriv f t*((β/Real.pi:ℝ):ℂ)):=by
    exact (A.comp 0 G).deriv
  have hp:0<1-‖f t‖^2:=by nlinarith [norm_nonneg (f t)]
  have hq:0<β/Real.pi:=by positivity
  rw [H,norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp,abs_of_pos hq] at S
  have S':‖deriv f t‖*(β/Real.pi)/(1-‖f t‖^2)≤1:=by
    simpa only [div_eq_mul_inv,mul_comm (1-‖f t‖^2)⁻¹] using S
  have S'' := (div_le_iff₀ hp).mp S'
  have T:‖deriv f t‖≤(1-‖f t‖^2)/(β/Real.pi):=
    (le_div_iff₀ hq).mpr (by simpa using S'')
  calc
    _≤_:=T
    _=Real.pi/β*(1-‖f t‖^2):=by rw [div_div_eq_mul_div];ring

theorem actual_MSS_rate {β:ℝ}(hb:0<β)(f:ℂ→ℂ)(hf:Differentiable ℂ f)
    (hm:∀z:ℂ,|z.im|<β/4→‖f z‖≤1)
    (t u:ℝ)(hu:0≤u)(h1:u<1)(hr:f t=u):
    ‖deriv f t‖/(1-u)≤2*Real.pi/β:=by
  have hn:‖f t‖=u:=by rw [hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  have H:=actual_strip_derivative hb f hf hm t (hn ▸ h1)
  rw [hn] at H
  have hp:0<1-u:=sub_pos.mpr h1
  calc
    _≤(Real.pi/β*(1-u^2))/(1-u):=div_le_div_of_nonneg_right H hp.le
    _=Real.pi/β*(1+u):=by field_simp [hp.ne'];ring
    _≤2*Real.pi/β:=by
      have hk:0≤Real.pi/β:=by positivity
      calc
        _≤Real.pi/β*2:=mul_le_mul_of_nonneg_left (by linarith) hk
        _=_:=by ring

#print axioms actual_strip_derivative
#print axioms actual_MSS_rate
end AdS5CFT4.SUSY.OTOC

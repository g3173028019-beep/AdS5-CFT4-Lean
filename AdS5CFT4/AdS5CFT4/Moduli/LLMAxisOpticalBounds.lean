import AdS5CFT4.Moduli.LLMAxisOpticalFill
/-! True radial optical coefficient bounds. Near each sharp inner
black disk the cap regularizes the optical rate; the gray limit
retains the inverse-height divergence. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Optical
open Real Finset Set Filter MeasureTheory
open scoped Topology Interval

def rayRate (N:ℕ)(y:ℝ):ℝ:=lightRate y (blackFill N y)
def greyRate(y:ℝ):ℝ:=lightRate y (cap 2 y/2)

theorem ray_nonneg {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):0≤rayRate N y:=by
  unfold rayRate lightRate
  positivity

theorem ray_half_bound {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    rayRate N y≤1/(2*y):=by
  have p:=black_range Np yp
  unfold rayRate lightRate
  rw [show (1:ℝ)/(2*y)=(1/2)/y by ring]
  apply div_le_div_of_nonneg_right _ yp.le
  apply sqrt_le_iff.mpr
  constructor
  · norm_num
  · nlinarith [sq_nonneg (blackFill N y-1/2)]

theorem ray_cap_bound {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    rayRate N y≤sqrt (N:ℝ):=by
  have p:=black_range Np yp
  have H:=filling_complement_inner Np yp
  unfold rayRate lightRate
  apply (div_le_iff₀ yp).mpr
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity : 0≤(N:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_right p.2.le (sub_pos.mpr p.2).le]

private theorem sqrt_fill_lower {P:ℝ}(p:0≤P)(q:P≤1):
    1/2-|P-1/2|≤sqrt (P*(1-P)):=by
  by_cases l:P≤1/2
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    have E:(1:ℝ)/2-(P-1/2)*(-1)=P:=by ring
    have H:P≤sqrt (P*(1-P)):=le_sqrt_of_sq_le (by nlinarith [mul_nonneg p (show 0≤1-2*P by linarith)])
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge l))]
    have H:1-P≤sqrt (P*(1-P)):=le_sqrt_of_sq_le
      (by nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0≤2*P-1 by linarith)])
    linarith

theorem ray_loss_bound {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    1/(2*y)-rayRate N y≤y/4+1/(2*(N:ℝ)*y^3):=by
  have p:=black_range Np yp
  have J:=sqrt_fill_lower p.1.le p.2.le
  have E:=half_axis_error Np yp
  have C:1/2-sqrt (blackFill N y*(1-blackFill N y))≤y^2/4+1/(2*(N:ℝ)*y^2):=by
    linarith only [J,E]
  unfold rayRate lightRate
  have K:=div_le_div_of_nonneg_right C yp.le
  convert K using 1 <;>field_simp [yp.ne'] <;>ring

theorem actual_sharp_null {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y)(X Y:ℝ):
    0<rayRate N y ∧
      Causal.shifted (hInv y (zfield (sharpDroplet N) 0 y)) X Y (rayRate N y) 0 0 1 0=0:=by
  have p:=black_range Np yp
  have h:=physical_radial_null yp p.1 p.2 X Y
  unfold zfield
  rw [actual_sharp_axis Np yp]
  rw [Causal.actual_cart_norm] at h
  exact h

theorem black_disk_rate {s y:ℝ}(sp:0<s)(yp:0<y):
    lightRate y (cap s y)=sqrt s/(s+y^2):=by
  have p:0<s+y^2:=by positivity
  have S:cap s y*(1-cap s y)=(sqrt s*y/(s+y^2))^2:=by
    unfold cap
    rw [div_pow,mul_pow,sq_sqrt sp.le]
    field_simp [p.ne']
    ring
  unfold lightRate
  rw [S,sqrt_sq (by positivity)]
  field_simp [p.ne',yp.ne']

theorem grey_scaled_limit:
    Tendsto (fun y=>y*greyRate y) (𝓝[>]0) (𝓝 (1/2)):=by
  have C:Continuous (fun y=>sqrt ((cap 2 y/2)*(1-cap 2 y/2))):=by
    unfold cap
    fun_prop (disch := first | positivity | (intro; positivity))
  have E:sqrt ((cap 2 0/2)*(1-cap 2 0/2))=1/2:=by
    norm_num [cap]
  have T:=C.continuousAt (x:=0)
  rw [ContinuousAt,E] at T
  apply (T.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y yp
  unfold greyRate lightRate
  field_simp [(show (0:ℝ)<y from yp).ne']

theorem grey_lower {y:ℝ}(yp:0<y)(le:y≤1):1/(3*y)≤greyRate y:=by
  have P:1/3≤cap 2 y/2:=by
    unfold cap
    have p:0<2+y^2:=by positivity
    field_simp [p.ne']
    nlinarith
  have Q:cap 2 y/2≤1/2:=by
    unfold cap
    have p:0<2+y^2:=by positivity
    field_simp [p.ne']
    nlinarith
  have H:cap 2 y/2≤sqrt ((cap 2 y/2)*(1-cap 2 y/2)):=le_sqrt_of_sq_le
    (by nlinarith [mul_nonneg (show 0≤cap 2 y/2 by linarith) (show 0≤1-2*(cap 2 y/2) by linarith)])
  unfold greyRate lightRate
  rw [show (1:ℝ)/(3*y)=(1/3)/y by ring]
  exact div_le_div_of_nonneg_right (P.trans H) yp.le

#print axioms ray_cap_bound
#print axioms ray_loss_bound
#print axioms actual_sharp_null
#print axioms grey_scaled_limit
end AdS5CFT4.Moduli.LLM.Optical

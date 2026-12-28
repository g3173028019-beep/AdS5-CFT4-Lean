import AdS5CFT4.Perturbative.ReggeEikonalHeat

/-! Exact impact-space kernel in 8 transverse dimensions from the
independently checked Fourier/Schwinger step. The radial heat integral
is finite by genuine integrable domination and computed from an
actual differentiated incomplete-Gamma primitive. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ReggeEikonal
open Real Complex MeasureTheory Set Filter
open scoped Topology

def radialIntegral (a c:ℝ):ℝ:=∫t in Ioi a,t^(-4:ℝ)*Real.exp (-(c/t))
def green (a:ℝ)(x:Q8):ℂ:=rawGreen a x/(2*π)^8

theorem heat_radial {a:ℝ}(ha:0<a)(x:Q8):
    green a x=(radialIntegral a (‖x‖^2/4)/(256*Real.pi^4):ℝ):=by
  have H:(∫t in Ioi a,((Real.pi/t)^4)*Real.exp (-‖x‖^2/(4*t)))=
      Real.pi^4*radialIntegral a (‖x‖^2/4):=by
    unfold radialIntegral
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ha.trans ht
    rw [Real.rpow_neg hp.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,div_pow]
    simp only [Nat.cast_ofNat]
    rw [show -‖x‖^2/(4*t)= -(‖x‖^2/4/t) by ring]
    ring
  rw [green,actual_green_heat ha,H]
  push_cast
  field_simp [Real.pi_ne_zero,show (Real.pi:ℂ)≠0 from Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;>ring

theorem radial_integrable {a c:ℝ}(ha:0<a)(hc:0≤c):
    IntegrableOn (fun t:ℝ=>t^(-4:ℝ)*Real.exp (-(c/t))) (Ioi a):=by
  have I:=integrableOn_Ioi_rpow_of_lt (a:=(-4:ℝ)) (by norm_num) ha
  have C:ContinuousOn (fun t:ℝ=>t^(-4:ℝ)*Real.exp (-(c/t))) (Ioi a):=by
    apply ContinuousOn.mul
    · exact continuousOn_id.rpow_const (fun t ht=>Or.inl (ha.trans ht).ne')
    · exact Real.continuous_exp.comp_continuousOn ((continuousOn_const.div continuousOn_id (fun t ht=>(ha.trans ht).ne')).neg)
  apply I.mono' (C.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=ha.trans ht
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (rpow_pos_of_pos hp _) (exp_pos _))]
  exact mul_le_of_le_one_right (rpow_nonneg hp.le _) (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hc hp.le)))

theorem radialCore_exact {a:ℝ}(ha:0<a):radialIntegral a 0=1/(3*a^3):=by
  unfold radialIntegral
  simp only [zero_div,neg_zero,Real.exp_zero,mul_one]
  rw [integral_Ioi_rpow_of_lt (by norm_num: (-4:ℝ) < -1) ha]
  rw [show (-4:ℝ)+1= -3 by norm_num,Real.rpow_neg ha.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  ring

theorem green_core {a:ℝ}(ha:0<a):green a 0=(1/(768*Real.pi^4*a^3):ℝ):=by
  rw [heat_radial ha,show ‖(0:Q8)‖^2/4=0 by norm_num,radialCore_exact ha]
  congr 1
  ring

def GammaPrimitive (c t:ℝ):ℝ:=
  Real.exp (-(c/t))*((c/t)^2+2*(c/t)+2)/c^3

theorem GammaPrimitive_jet {c t:ℝ}(hc:0<c)(ht:0<t):
    HasDerivAt (GammaPrimitive c) (t^(-4:ℝ)*Real.exp (-(c/t))) t:=by
  have D:HasDerivAt (fun x:ℝ=>c/x) (-c/t^2) t:=by
    convert ((hasDerivAt_const t c).div (hasDerivAt_id t) ht.ne') using 1
    · funext x
      simp [Pi.div_apply,div_eq_mul_inv]
    · simp [id_eq] <;>ring
  have A:=D.neg.exp
  have B:=((D.pow 2).add (D.const_mul 2)).add_const 2
  apply ((A.mul B).div_const (c^3)).congr_deriv
  rw [Real.rpow_neg ht.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  dsimp
  field_simp [hc.ne',ht.ne']
  ring

theorem GammaPrimitive_limit {c:ℝ}(hc:0<c):
    Tendsto (GammaPrimitive c) atTop (𝓝 (2/c^3)):=by
  have D:Tendsto (fun t:ℝ=>c/t) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul c
  have A:=Real.continuous_exp.continuousAt.tendsto.comp D.neg
  have B:=((D.pow 2).add (D.const_mul 2)).add_const 2
  unfold GammaPrimitive
  simpa using (A.mul B).div_const (c^3)

theorem radial_exact {a c:ℝ}(ha:0<a)(hc:0<c):
    radialIntegral a c=(2-Real.exp (-(c/a))*((c/a)^2+2*(c/a)+2))/c^3:=by
  unfold radialIntegral
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht=>GammaPrimitive_jet hc (ha.trans_le ht)) (radial_integrable ha hc.le) (GammaPrimitive_limit hc)]
  unfold GammaPrimitive
  ring

theorem green_exact {a:ℝ}(ha:0<a){x:Q8}(hx:x≠0):
    green a x=((2-Real.exp (-(‖x‖^2/4/a))*((‖x‖^2/4/a)^2+2*(‖x‖^2/4/a)+2))/
      ((‖x‖^2/4)^3*(256*Real.pi^4)):ℝ):=by
  rw [heat_radial ha,radial_exact ha (by have :=norm_pos_iff.mpr hx;positivity)]
  congr 1
  rw [div_div]

#print axioms heat_radial
#print axioms green_core
#print axioms GammaPrimitive_jet
#print axioms radial_exact
#print axioms green_exact
end AdS5CFT4.Perturbative.ReggeEikonal

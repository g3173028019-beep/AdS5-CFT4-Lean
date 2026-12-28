import AdS5CFT4.Moduli.D3SymmetricThermalRouthian
/-! Actual radial shape Euler equation of the finite-temperature
fixed-k wrapped D3 and its regular-tip condition. The
noncollapsed zero-temperature BPS linear embedding fails this
necessary smooth finite-temperature condition for every κ>0.
No global existence or nonexistence of other expanded saddles
is inferred. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3SymmetricThermal
open Real Filter Set
open scoped Topology ContDiff

def momentum(z r w κ:ℝ):ℝ:=shapeAmp z r κ*f z*w/(z^4*shapeSpeed z w)-rr z*r^2
def force(z r w κ:ℝ):ℝ:=2*r^3*shapeSpeed z w/(z^4*shapeAmp z r κ)-2*rr z*r*w

theorem actual_shape_momentum{z:ℝ}(hz:z∈Ioo (0:ℝ) 1)(r w κ:ℝ):
    HasDerivAt (fun y=>routhian z r y κ) (momentum z r w κ) w:=by
  have F:=f_pos hz
  have H:0<1+f z*w^2:=add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg F.le (sq_nonneg w))
  have A:=((((hasDerivAt_id' w).pow 2).const_mul (f z)).const_add 1).sqrt H.ne'
  have B:=((A.const_mul (shapeAmp z r κ)).div_const (z^4)).sub
    ((hasDerivAt_id' w).const_mul (rr z*r^2))
  unfold routhian shapeSpeed wz momentum
  apply B.congr_deriv
  simp only [Pi.pow_apply,shapeSpeed]
  ring

theorem actual_shape_force{z κ:ℝ}(hz:0<z)(hk:0<κ)(r w:ℝ):
    HasDerivAt (fun y=>routhian z y w κ) (force z r w κ) r:=by
  have H:0<r^4+κ^2*z^4:=by positivity
  have A:=(((hasDerivAt_id' r).pow 4).add_const (κ^2*z^4)).sqrt H.ne'
  have B:=((A.mul_const (shapeSpeed z w)).div_const (z^4)).sub
    (((hasDerivAt_id' r).pow 2).const_mul (rr z*w))
  unfold routhian shapeAmp wz force
  convert B using 1
  · funext x
    simp only [Pi.sub_apply,Pi.pow_apply]
    ring
  · simp only [shapeAmp,Pi.pow_apply];ring

theorem f_horizon:f 1=0:=by norm_num [f,Localization.ThermalString.black]
theorem f_horizon_derivative:HasDerivAt f (-4) 1:=by
  unfold f Localization.ThermalString.black
  convert (hasDerivAt_const (1:ℝ) (1:ℝ)).sub ((hasDerivAt_id' 1).pow 4) using 1 <;>norm_num

theorem actual_tip_momentum_jet{κ:ℝ}(hk:0<κ){r w:ℝ→ℝ}{dp dq:ℝ}
    (dr:HasDerivAt r dp 1)(dw:HasDerivAt w dq 1):
    HasDerivAt (fun z=>momentum z (r z) (w z) κ)
      (-4*shapeAmp 1 (r 1) κ*w 1+4*(r 1)^2) 1:=by
  let M:=fun z=>shapeAmp z (r z) κ*w z/(z^4*shapeSpeed z (w z))
  have rD:=dr.differentiableAt
  have wD:=dw.differentiableAt
  have BA:0<(r 1)^4+κ^2*(1:ℝ)^4:=by positivity
  have BS:0<1+f 1*(w 1)^2:=by rw [f_horizon];norm_num
  have AD:DifferentiableAt ℝ (fun z=>shapeAmp z (r z) κ) 1:=by
    unfold shapeAmp
    fun_prop (disch:=first | exact BA.ne' | positivity)
  have SD:DifferentiableAt ℝ (fun z=>shapeSpeed z (w z)) 1:=by
    unfold shapeSpeed f Localization.ThermalString.black
    fun_prop (disch:=norm_num)
  have S0:shapeSpeed 1 (w 1)=1:=by simp [shapeSpeed,f_horizon]
  have MD:DifferentiableAt ℝ M 1:=by
    dsimp [M]
    fun_prop (disch:=rw [S0];norm_num)
  have RD:HasDerivAt rr (-4) 1:=by simpa using rr_derivative (z:=1) (by norm_num)
  have H:=(f_horizon_derivative.mul MD.hasDerivAt).sub (RD.mul (dr.pow 2))
  have J: (fun z=>momentum z (r z) (w z) κ) =
      (f*M-rr*(r^2)):=by
    funext z
    unfold momentum M
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  rw [J]
  apply H.congr_deriv
  simp [f_horizon,rr_horizon_zero,M,S0]
  ring

theorem actual_tip_force(κ r w:ℝ):
    force 1 r w κ=2*r^3/shapeAmp 1 r κ:=by
  simp [force,shapeSpeed,f_horizon,rr_horizon_zero]

theorem actual_tip_relation{κ:ℝ}(hk:0<κ){r w:ℝ→ℝ}{dp dq:ℝ}
    (dr:HasDerivAt r dp 1)(dw:HasDerivAt w dq 1)
    (E:HasDerivAt (fun z=>momentum z (r z) (w z) κ) (force 1 (r 1) (w 1) κ) 1):
    -4*shapeAmp 1 (r 1) κ*w 1+4*(r 1)^2=2*(r 1)^3/shapeAmp 1 (r 1) κ:=by
  have J:=(actual_tip_momentum_jet hk dr dw).unique E
  rw [actual_tip_force] at J
  exact J

theorem actual_tip_relation_from_exterior{κ:ℝ}(hk:0<κ){r w:ℝ→ℝ}{dp dq:ℝ}
    (dr:HasDerivAt r dp 1)(dw:HasDerivAt w dq 1)
    (C:ContinuousAt (fun z=>deriv (fun t=>momentum t (r t) (w t) κ) z) 1)
    (F:ContinuousAt (fun z=>force z (r z) (w z) κ) 1)
    (EL:∀z∈Ioo (0:ℝ) 1,deriv (fun t=>momentum t (r t) (w t) κ) z=force z (r z) (w z) κ):
    -4*shapeAmp 1 (r 1) κ*w 1+4*(r 1)^2=2*(r 1)^3/shapeAmp 1 (r 1) κ:=by
  have L: Tendsto (fun z=>deriv (fun t=>momentum t (r t) (w t) κ) z)
      (𝓝[<] (1:ℝ)) (𝓝 (deriv (fun t=>momentum t (r t) (w t) κ) 1)):=C.continuousWithinAt
  have R:Tendsto (fun z=>force z (r z) (w z) κ) (𝓝[<] (1:ℝ))
      (𝓝 (force 1 (r 1) (w 1) κ)):=F.continuousWithinAt
  have E:(fun z=>deriv (fun t=>momentum t (r t) (w t) κ) z)=ᶠ[𝓝[<] (1:ℝ)]
      (fun z=>force z (r z) (w z) κ):=by
    have Z:∀ᶠ z:ℝ in 𝓝[<] 1,z∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [Z] with z hz
    exact EL z hz
  have eq:=tendsto_nhds_unique (L.congr' E) R
  rw [(actual_tip_momentum_jet hk dr dw).deriv,actual_tip_force] at eq
  exact eq

theorem actual_tip_slope{κ r w:ℝ}(hk:0<κ)
    (eq:-4*shapeAmp 1 r κ*w+4*r^2=2*r^3/shapeAmp 1 r κ):
    w=r^2/shapeAmp 1 r κ-r^3/(2*(shapeAmp 1 r κ)^2):=by
  have A:0<shapeAmp 1 r κ:=by unfold shapeAmp;positivity
  field_simp [A.ne'] at eq ⊢
  linear_combination -eq/2

/-- Local finite-temperature necessary condition rules out the
old BPS linear profile at any positive charge. -/
theorem actual_linear_tip_incompatible{κ:ℝ}(hk:0<κ):
    -4*shapeAmp 1 κ κ*κ+4*κ^2≠2*κ^3/shapeAmp 1 κ κ:=by
  have A:0<shapeAmp 1 κ κ:=by unfold shapeAmp;positivity
  have B:shapeAmp 1 κ κ>κ:=by
    have D:(shapeAmp 1 κ κ)^2=κ^4+κ^2:=by unfold shapeAmp;simp only [one_pow,mul_one];exact sq_sqrt (by positivity)
    nlinarith [pow_pos hk 4]
  have P:0<2*κ^3/shapeAmp 1 κ κ:=by positivity
  have N:-4*shapeAmp 1 κ κ*κ+4*κ^2<0:=by nlinarith [mul_pos (sub_pos.mpr B) hk]
  exact (N.trans P).ne

theorem actual_linear_profile_not_finite_T{κ:ℝ}(hk:0<κ):
    ¬ (∀z∈Ioo (0:ℝ) 1,deriv (fun t=>momentum t (κ*t) κ κ) z=force z (κ*z) κ κ) :=by
  intro EL
  have rD:HasDerivAt (fun z:ℝ=>κ*z) κ 1:=by simpa using (hasDerivAt_id' (1:ℝ)).const_mul κ
  have wD:HasDerivAt (fun _ :ℝ=>κ) 0 1:=hasDerivAt_const _ _
  have B:0<(κ*1)^4+κ^2*(1:ℝ)^4:=by positivity
  have A:ContDiffAt ℝ 2 (fun z=>shapeAmp z (κ*z) κ) 1:=by
    unfold shapeAmp
    fun_prop (disch:=norm_num;positivity)
  have SD:ContDiffAt ℝ 2 (fun z=>shapeSpeed z κ) 1:=by
    unfold shapeSpeed f Localization.ThermalString.black
    fun_prop (disch:=norm_num)
  have C:ContDiffAt ℝ 2 (fun z=>momentum z (κ*z) κ κ) 1:=by
    unfold momentum rr f Localization.ThermalString.black
    fun_prop (disch:=first | simp [shapeSpeed,f_horizon] | norm_num)
  have D:ContinuousAt (fun z=>deriv (fun t=>momentum t (κ*t) κ κ) z) 1:=by
    exact (C.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have F:ContinuousAt (fun z=>force z (κ*z) κ κ) 1:=by
    have A1:=A.continuousAt
    have S1:=SD.continuousAt
    unfold force rr
    have BA:shapeAmp 1 (κ*1) κ≠0:=by unfold shapeAmp;positivity
    fun_prop (disch:=first | exact BA | positivity | norm_num)
  have E:=actual_tip_relation_from_exterior hk rD wD D F EL
  simp only [mul_one] at E
  exact actual_linear_tip_incompatible hk E

/-- The same coordinate conventions in the zero-temperature f=1
background. The additive constant shift of the C4 gauge is a
local boundary derivative and does not change this EL check. -/
def zeroMomentum(z r w κ:ℝ):ℝ:=
    shapeAmp z r κ*w/(z^4*sqrt (1+w^2))-r^2/z^4
def zeroForce(z r w κ:ℝ):ℝ:=
    2*r^3*sqrt (1+w^2)/(z^4*shapeAmp z r κ)-2*r*w/z^4

theorem actual_zeroT_linear{z κ:ℝ}(hz:0<z)(hk:0<κ):
    zeroMomentum z (κ*z) κ κ=0 ∧ zeroForce z (κ*z) κ κ=0:=by
  have P:0<sqrt (1+κ^2):=sqrt_pos.mpr (by positivity)
  have B:shapeAmp z (κ*z) κ=κ*z^2*sqrt (1+κ^2):=by
    unfold shapeAmp
    rw [show (κ*z)^4+κ^2*z^4=(κ*z^2)^2*(1+κ^2) by ring,
      sqrt_mul (by positivity),sqrt_sq (by positivity)]
  unfold zeroMomentum zeroForce
  rw [B]
  constructor <;>field_simp [P.ne',hz.ne',hk.ne'] <;>ring


#print axioms actual_shape_momentum
#print axioms actual_shape_force
#print axioms actual_tip_momentum_jet
#print axioms actual_tip_relation_from_exterior
#print axioms actual_zeroT_linear
#print axioms actual_linear_profile_not_finite_T
end AdS5CFT4.Moduli.D3SymmetricThermal

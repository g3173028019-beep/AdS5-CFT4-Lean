import AdS5CFT4.Moduli.D3SymmetricThermalGeometry
/-! The fixed fundamental-string displacement is eliminated from
the literal local D3 Born-Infeld plus RR action at every radial
shape jet. This is not the old constant AdS2×S2 leaf: f(z) and
the actual spatial profile r(z) remain inside the velocity
factor. The stationary charge is the original calibrated k. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3SymmetricThermal
open Real Set

def rawLag(z r w E:ℝ):ℝ:= -areaSphere z r*sqrt (area2 z w^2-E^2)+wz z r w
def shiftedAmplitude(z r κ:ℝ):ℝ:=sqrt (areaSphere z r^2+κ^2)
def optE(z r w κ:ℝ):ℝ:=area2 z w*κ/shiftedAmplitude z r κ
def shapeAmp(z r κ:ℝ):ℝ:=sqrt (r^4+κ^2*z^4)
def shapeSpeed(z w:ℝ):ℝ:=sqrt (1+f z*w^2)
def routhian(z r w κ:ℝ):ℝ:=shapeAmp z r κ*shapeSpeed z w/z^4-wz z r w

theorem actual_areaSphere_pos{z r:ℝ}(hz:0<z)(hr:0<r):0<areaSphere z r:=by unfold areaSphere;positivity

theorem actual_shifted_amp{z r κ:ℝ}(hz:0<z):
    shiftedAmplitude z r κ=shapeAmp z r κ/z^2:=by
  unfold shiftedAmplitude shapeAmp areaSphere
  rw [show (r^2/z^2)^2+κ^2=(r^4+κ^2*z^4)/(z^2)^2 by field_simp [hz.ne'],
    sqrt_div (by positivity),sqrt_sq (by positivity)]

theorem actual_electric_jet(z r w:ℝ){E:ℝ}(h:0<area2 z w^2-E^2):
    HasDerivAt (rawLag z r w)
      (areaSphere z r*E/sqrt (area2 z w^2-E^2)) E:=by
  have H:=(((((hasDerivAt_const E (area2 z w^2))).sub
      ((hasDerivAt_id' E).pow 2)).sqrt h.ne').const_mul (-(areaSphere z r))).add_const (wz z r w)
  apply H.congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring

theorem actual_fixed_charge_electric{z r w κ:ℝ}(hz:z∈Ioo (0:ℝ) 1)(hr:0<r)(hk:0<κ):
    0<optE z r w κ ∧ optE z r w κ<area2 z w ∧
    HasDerivAt (rawLag z r w) κ (optE z r w κ) ∧
      κ*optE z r w κ-rawLag z r w (optE z r w κ)=routhian z r w κ:=by
  have F:=f_pos hz
  let V:=area2 z w
  let a:=areaSphere z r
  let A:=shiftedAmplitude z r κ
  have Vp:0<V:=by
    dsimp [V,area2]
    exact div_pos (sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg F.le (sq_nonneg w)))) (sq_pos_of_pos hz.1)
  have ap:0<a:=actual_areaSphere_pos hz.1 hr
  have Ap:0<A:=by dsimp [A,shiftedAmplitude];positivity
  have A2:A^2=a^2+κ^2:=by dsimp [A,shiftedAmplitude,a];rw [sq_sqrt (by positivity)]
  have AK:κ<A:=by nlinarith [sq_pos_of_pos ap]
  have E0:optE z r w κ=V*κ/A:=rfl
  have P:0<optE z r w κ:=by rw [E0];positivity
  have Q:optE z r w κ<V:=by
    rw [E0]
    apply (div_lt_iff₀ Ap).mpr
    exact mul_lt_mul_of_pos_left AK Vp
  have R:area2 z w^2-(optE z r w κ)^2=(V*a/A)^2:=by
    rw [E0]
    change V^2-(V*κ/A)^2=_
    field_simp [Ap.ne']
    linear_combination A2
  have D:sqrt (area2 z w^2-(optE z r w κ)^2)=V*a/A:=by
    rw [R,sqrt_sq (by positivity)]
  have H:0<area2 z w^2-(optE z r w κ)^2:=by rw [R];positivity
  refine ⟨P,Q,?_,?_⟩
  · apply (actual_electric_jet z r w H).congr_deriv
    rw [D,E0]
    change a*(V*κ/A)/(V*a/A)=κ
    field_simp [Ap.ne',Vp.ne',ap.ne']
  · unfold rawLag
    rw [D,E0]
    change κ*(V*κ/A)-(-a*(V*a/A)+wz z r w)=_
    have J:κ*(V*κ/A)-(-a*(V*a/A)+wz z r w)=V*A-wz z r w:=by
      field_simp [Ap.ne']
      linear_combination -V*A2
    rw [J]
    unfold V A
    rw [actual_shifted_amp hz.1]
    unfold area2 routhian shapeSpeed
    ring

theorem actual_borninfeld_action{z r θ w E:ℝ}(hz:z∈Ioo (0:ℝ) 1)(hr:0<r)
    (he:E/area2 z w∈Icc (-1:ℝ) 1)(ht:0≤sin θ):
    -sqrt (-(dbiMatrix z r θ w E).det)+wz z r w*sin θ=
      rawLag z r w E*sin θ:=by
  have F:=f_pos hz
  have V:0<area2 z w:=by
    unfold area2
    exact div_pos (sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg F.le (sq_nonneg w)))) (sq_pos_of_pos hz.1)
  have H:area2 z w*(E/area2 z w)=E:=by field_simp
  have E2:=actual_DBI_density (w:=w) hz hr he ht
  rw [H] at E2
  rw [E2]
  have P:0≤1-(E/area2 z w)^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (show 0≤1+E/area2 z w by linarith [he.1])]
  have Q:area2 z w*sqrt (1-(E/area2 z w)^2)=sqrt (area2 z w^2-E^2):=by
    rw [←sqrt_sq V.le,←sqrt_mul (sq_nonneg _)]
    congr 1
    rw [sqrt_sq V.le]
    field_simp [V.ne']
  unfold rawLag
  calc
    _= -(areaSphere z r*sin θ)*(area2 z w*sqrt (1-(E/area2 z w)^2))+wz z r w*sin θ:=by ring
    _=_:=by rw [Q];ring

#print axioms actual_fixed_charge_electric
#print axioms actual_borninfeld_action
end AdS5CFT4.Moduli.D3SymmetricThermal

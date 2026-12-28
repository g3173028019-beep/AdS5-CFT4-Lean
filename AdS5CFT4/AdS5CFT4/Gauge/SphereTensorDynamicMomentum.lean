import AdS5CFT4.Gauge.SphereTensorDynamicFrame
import AdS5CFT4.Gauge.SphereTensorEFCurrent
/-! Original EF momentum of the actual compact complex solution.
The radial lapse and angular/frequency frame identities here are
ordinary functions on the true exterior H<r. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor.Dynamic
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open AdS5CFT4.Gauge.MagneticShear.Compact (weightAt weightCont weightInt)
open AdS5CFT4.Moduli.Global Real Complex Filter Set MeasureTheory
open scoped Interval Topology
def zAt(H r:ℝ):ℝ:=H/r
def zD(H r:ℝ):ℝ:= -H/r^2
theorem z_jet {H r:ℝ}(hr:0<r):HasDerivAt (zAt H) (zD H r) r:=by
  convert (hasDerivAt_const r H).div (hasDerivAt_id' r) hr.ne' using 1
  · rfl
  · unfold zD;ring
theorem z_inside {H r:ℝ}(hp:0<H)(hr:H<r):0<zAt H r ∧ zAt H r<1:=
  ⟨div_pos hp (hp.trans hr),(div_lt_one (hp.trans hr)).2 hr⟩
def frequencyPart(w:CSpace)(z:ℝ):ℂ:=profile w z/(z:ℂ)^3-1-∫t in z..1,weightAt w t
theorem frequency_jet(w:CSpace){z:ℝ}(hz:0<z)(hu:z≤1):
    HasDerivAt (frequencyPart w) (2*w (clip z)/(z:ℂ)^3-3*profile w z/(z:ℂ)^4) z:=by
  have R:=((hasDerivAt_id' z).ofReal_comp).pow 3
  have M:Measurable (weightAt w):=by
    unfold weightAt AdS5CFT4.Gauge.MagneticShear.Compact.valAt
    exact (w.continuous.comp clipC).measurable.div (by fun_prop)
  have J:=intervalIntegral.integral_hasDerivAt_left (weightInt w hz hu) M.stronglyMeasurable.stronglyMeasurableAtFilter (weightCont w hz)
  apply ((((profile_jet w z).div R (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz.ne'))).sub_const 1).sub J).congr_deriv
  unfold weightAt AdS5CFT4.Gauge.MagneticShear.Compact.valAt
  simp only [Pi.pow_apply,Complex.ofReal_one]
  field_simp [Complex.ofReal_ne_zero.mpr hz.ne'] <;>ring
def harmonic(L H:ℝ)(h:8<H^2/L^2)(ω r:ℝ):ℂ:=profile (slope (H^2/L^2) h (-I*(ω:ℂ)*H)) (zAt H r)
def slopeR(L H:ℝ)(h:8<H^2/L^2)(ω r:ℝ):ℂ:=
  slope (H^2/L^2) h (-I*(ω:ℂ)*H) (clip (zAt H r)) * (zD H r:ℂ)
theorem harmonic_jet {L H r:ℝ}(h:8<H^2/L^2)(hr:0<r)(ω:ℝ):
    HasDerivAt (harmonic L H h ω) (slopeR L H h ω r) r:=
  by
  apply ((profile_jet _ _).scomp r (z_jet hr)).congr_deriv
  rw [Complex.real_smul]
  unfold slopeR
  ring
private theorem plain_momentum_algebra (H z d ω A B:ℂ)(hz:z≠0)(hd:d≠0)(hp:1+z≠0):
    (-H^2/z)*((1-z^2)*d/z^2)*(-(4*z/d)*A+(-I*ω*H)*B/((1+z)*d))=
      4*H^2*((1-z^2)/z^2*A)+I*ω*H^3*((1-z)*B/z^3):=by
  field_simp [hz,hd,hp]
  ring
theorem original_momentum {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(h:8<H^2/L^2)(ω:ℝ)
    (hs:‖-I*(ω:ℂ)*H‖<1):
    (radialP L H r:ℂ)*slopeR L H h ω r =
      4*(H:ℂ)^2*angularPrimitive (slope (H^2/L^2) h (-I*(ω:ℂ)*H)) (radialX H r) +
      I*(ω:ℂ)*(H:ℂ)^3*frequencyPart (slope (H^2/L^2) h (-I*(ω:ℂ)*H)) (zAt H r):=by
  set a:=H^2/L^2
  set z:=zAt H r
  let w:=slope a h (-I*(ω:ℂ)*H)
  obtain ⟨A,B⟩:=z_inside hp hr
  let Z:Seg:=⟨z,⟨A.le,B.le⟩⟩
  have K:clip z=Z:=projIcc_of_mem zero_le_one Z.property
  have E:=congrArg (fun f:CSpace=>f Z) (slope_fixed h hs)
  change -(angCoef a Z:ℂ)*avg w Z+(-I*(ω:ℂ)*H)*((freqNum Z:ℂ)-AdS5CFT4.Gauge.ShearVolterra.integralOp w Z)/(freqDen a Z:ℂ)=w Z at E
  have S:=angular_avg_frame w (z:=Z) A B
  have T:=frequency_frame w (z:=Z) A
  have X:(toX Z:ℝ)=radialX H r:=by change 1-(H/r)^2=1-H^2/r^2;ring
  rw [X] at S
  have F0:F L (mass L H) r=(1-z^2)*(a+(a+1)*z^2)/z^2:=by
    unfold F mass a z zAt
    field_simp [hl.ne',hp.ne',(hp.trans hr).ne'] <;>ring
  have D0:r^3*zD H r= -H^2/z:=by unfold zD z zAt;field_simp [hp.ne',(hp.trans hr).ne'] <;>ring
  unfold slopeR radialP
  rw [show zAt H r=z by rfl,K,F0]
  change ((r^3*((1-z^2)*(a+(a+1)*z^2)/z^2):ℝ):ℂ)*(w Z*(zD H r:ℂ))=_
  rw [show ((r^3*((1-z^2)*(a+(a+1)*z^2)/z^2):ℝ):ℂ)*(w Z*(zD H r:ℂ))=
      ((r^3*zD H r:ℝ):ℂ)*(((1-z^2)*(a+(a+1)*z^2)/z^2:ℝ):ℂ)*w Z by push_cast;ring,D0,←E,S]
  have Q:profile w z-z^3*(1+∫t in z..1,weightAt w t)=(1-(z:ℂ))*((freqNum Z:ℂ)-AdS5CFT4.Gauge.ShearVolterra.integralOp w Z):=by
    exact T.symm
  have P:frequencyPart w z=((1-(z:ℂ))*((freqNum Z:ℂ)-AdS5CFT4.Gauge.ShearVolterra.integralOp w Z))/(z:ℂ)^3:=by
    unfold frequencyPart
    rw [←Q]
    have N:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr A.ne'
    apply (eq_div_iff (pow_ne_zero 3 N)).2
    field_simp [N] <;>ring
  change _=4*(H:ℂ)^2*((1-(z:ℂ)^2)/(z:ℂ)^2*avg w Z)+I*(ω:ℂ)*(H:ℂ)^3*frequencyPart w z
  rw [P]
  unfold angCoef freqDen den
  dsimp only [Z]
  push_cast
  have NZ:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr A.ne'
  have ND:(a:ℂ)+(a+1)*(z:ℂ)^2≠0:=by
    have aa:0<a:=by linarith
    have B0:0<a+(a+1)*z^2:=by positivity
    exact_mod_cast B0.ne'
  have N1:(1:ℂ)+z≠0:=by exact_mod_cast (show (1:ℝ)+z≠0 by linarith)
  exact plain_momentum_algebra H z ((a:ℂ)+(a+1)*(z:ℂ)^2) ω _ _ NZ ND N1
#print axioms original_momentum
end AdS5CFT4.Gauge.SphereTensor.Dynamic

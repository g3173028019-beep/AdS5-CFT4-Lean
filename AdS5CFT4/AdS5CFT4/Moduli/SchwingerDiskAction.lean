import AdS5CFT4.Moduli.SchwingerDiskMinimum
import AdS5CFT4.Moduli.D3Flux
import AdS5CFT4.Moduli.StretchedString
/-! Semenoff–Zarembo arXiv:1109.2920 finite-mass Coulomb W-boson
worldsheet exponent, with its actual finite-cutoff calibrated disk
and measured boundary electric Wilson integral. The radius mode is a
maximum while graph shape at fixed radius is a minimum; the full
quantum fluctuation determinant is not inferred. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerDisk
open Real Filter Set MeasureTheory Matrix
open scoped Topology Interval
def circleX(R θ:ℝ):ℝ:=R*cos θ
def circleY(R θ:ℝ):ℝ:=R*sin θ
theorem circle_jet(R θ:ℝ):
    HasDerivAt (circleX R) (-R*sin θ) θ ∧ HasDerivAt (circleY R) (R*cos θ) θ:=by
  constructor
  · apply ((hasDerivAt_cos θ).const_mul R).congr_deriv;ring
  · exact (hasDerivAt_sin θ).const_mul R
def electricBoundary(E R:ℝ):ℝ:= -E/2*
  (∫θ in (0:ℝ)..2*π,circleX R θ*deriv (circleY R) θ-circleY R θ*deriv (circleX R) θ)
theorem actual_electricBoundary(E R:ℝ):electricBoundary E R= -π*E*R^2:=by
  have h(θ:ℝ):circleX R θ*deriv (circleY R) θ-circleY R θ*deriv (circleX R) θ=R^2:=by
    rw [(circle_jet R θ).1.deriv,(circle_jet R θ).2.deriv]
    unfold circleX circleY
    linear_combination R^2*cos_sq_add_sin_sq θ
  unfold electricBoundary
  simp_rw [h,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring
def critical(T L z:ℝ):ℝ:=T*L^2/z^2
def Wmass(T L z:ℝ):ℝ:=T*L^2/z
def diskAction(T L z E R:ℝ):ℝ:=T*capArea L R z+electricBoundary E R
def uRadius(z R:ℝ):ℝ:=sqrt (1+(R/z)^2)
def actionU(T L z E u:ℝ):ℝ:=2*π*T*L^2*(u-1)-π*E*z^2*(u^2-1)
theorem geom_u {z:ℝ}(zp:0<z)(R:ℝ):calibration R z=uRadius z R:=by
  unfold calibration uRadius
  calc
    sqrt (R^2+z^2)/z = sqrt ((R^2+z^2)/z^2) := by
      rw [sqrt_div' _ (sq_nonneg z),sqrt_sq zp.le]
    _ = sqrt (1+(R/z)^2) := by
      congr 1
      field_simp [zp.ne'];ring
theorem action_measured {z:ℝ}(zp:0<z)(T L E R:ℝ):
    diskAction T L z E R=actionU T L z E (uRadius z R):=by
  unfold diskAction capArea actionU
  rw [actual_electricBoundary,geom_u zp]
  unfold uRadius
  rw [sq_sqrt (by positivity)]
  field_simp [zp.ne'];ring
theorem uRadius_ge(z R:ℝ):1≤uRadius z R:=by
  unfold uRadius
  have e:=sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (R/z)) : (1:ℝ)≤1+(R/z)^2)
  simpa using e
def starU(T L z E:ℝ):ℝ:=critical T L z/E
def starRadius(T L z E:ℝ):ℝ:=z*sqrt ((starU T L z E)^2-1)
def instanton(T L z E:ℝ):ℝ:=π*Wmass T L z^2/E-2*π*T*L^2+π*E*z^2
theorem actual_star_u {T L z E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)(ep:0<E)(sub:E<critical T L z):
    0<starRadius T L z E ∧ uRadius z (starRadius T L z E)=starU T L z E:=by
  have u:1<starU T L z E:=(lt_div_iff₀ ep).mpr (by simpa using sub)
  have up:0<starU T L z E:=zero_lt_one.trans u
  have e:0<starU T L z E^2-1:=by nlinarith
  constructor
  · unfold starRadius;positivity
  · unfold uRadius starRadius
    rw [mul_div_cancel_left₀ _ zp.ne',sq_sqrt e.le]
    rw [show 1+(starU T L z E^2-1)=starU T L z E^2 by ring,sqrt_sq up.le]
theorem square_action {z E:ℝ}(zp:0<z)(ep:0<E)(T L u:ℝ):
    actionU T L z E u=instanton T L z E-π*E*z^2*(u-starU T L z E)^2:=by
  unfold actionU instanton Wmass starU critical
  field_simp [zp.ne',ep.ne'] <;>ring
theorem actual_saddle {T L z E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)(ep:0<E)(sub:E<critical T L z):
    0<starRadius T L z E ∧
    diskAction T L z E (starRadius T L z E)=instanton T L z E ∧
    ∀R:ℝ,diskAction T L z E R ≤ instanton T L z E:=by
  have e:=actual_star_u tp lp zp ep sub
  refine ⟨e.1,?_,?_⟩
  · rw [action_measured zp,e.2,square_action zp ep,sub_self,zero_pow (by decide),mul_zero,sub_zero]
  · intro R
    rw [action_measured zp,square_action zp ep]
    exact sub_le_self _ (by positivity)
theorem actual_radius_jet {z:ℝ}(zp:0<z)(T L E R:ℝ):
    HasDerivAt (diskAction T L z E) (2*π*R*(T*L^2/(z*sqrt (R^2+z^2))-E)) R:=by
  have eq:diskAction T L z E=fun r=>T*(2*π*L^2*(calibration r z-1))-π*E*r^2:=by
    funext r;rw [diskAction,capArea,actual_electricBoundary];ring
  rw [eq]
  have d:=actual_cal_jet (Z:=fun _:ℝ=>z) (r:=R) zp (hasDerivAt_const R z)
  apply (((((d.sub_const 1).const_mul (2*π*L^2)).const_mul T).sub ((hasDerivAt_pow 2 R).const_mul (π*E)))).congr_deriv
  unfold calD
  ring
theorem critical_no_barrier {T L z E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)(sup:critical T L z≤E)(R:ℝ):
    diskAction T L z E R≤0:=by
  have cp:0<critical T L z:=by unfold critical;positivity
  have ep:0<E:=cp.trans_le sup
  rw [action_measured zp]
  have u:=uRadius_ge z R
  have e:actionU T L z E (uRadius z R)=π*z^2*(uRadius z R-1)*
      (2*critical T L z-E*(uRadius z R+1)):=by
    unfold actionU critical
    field_simp [zp.ne'];ring
  rw [e]
  have er:0≤π*z^2*(uRadius z R-1):=by positivity [sub_nonneg.mpr u]
  have neg:2*critical T L z-E*(uRadius z R+1)≤0:=by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr u)]
  exact mul_nonpos_of_nonneg_of_nonpos er neg
theorem true_instanton_form {T L z E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)(ep:0<E):
    instanton T L z E=π*T*L^2*(sqrt (critical T L z/E)-sqrt (E/critical T L z))^2:=by
  have cp:0<critical T L z:=by unfold critical;positivity
  have e:sqrt (critical T L z/E)*sqrt (E/critical T L z)=1:=by
    rw [←sqrt_mul (div_nonneg cp.le ep.le)]
    rw [show critical T L z/E*(E/critical T L z)=1 by field_simp [cp.ne',ep.ne'],sqrt_one]
  rw [sub_sq, sq_sqrt (div_nonneg cp.le ep.le),sq_sqrt (div_nonneg ep.le cp.le)]
  have e2:2*sqrt (critical T L z/E)*sqrt (E/critical T L z)=2:=by rw [mul_assoc,e,mul_one]
  rw [e2]
  unfold instanton Wmass critical
  field_simp [tp.ne',lp.ne',zp.ne',ep.ne']
theorem weak_field_shift(T L z:ℝ):
    Tendsto (fun E=>instanton T L z E-π*Wmass T L z^2/E) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π*T*L^2)):=by
  have e:(fun E=>instanton T L z E-π*Wmass T L z^2/E)=fun E=> -2*π*T*L^2+π*E*z^2:=by
    funext E;unfold instanton;ring
  rw [e]
  have h:Continuous (fun E:ℝ=> -2*π*T*L^2+π*E*z^2):=by fun_prop
  simpa using (h.continuousAt.continuousWithinAt : ContinuousWithinAt (fun E:ℝ=> -2*π*T*L^2+π*E*z^2) (Ioi 0) 0).tendsto
#print axioms actual_electricBoundary
#print axioms actual_saddle
#print axioms critical_no_barrier
#print axioms true_instanton_form
#print axioms weak_field_shift
end AdS5CFT4.Moduli.SchwingerDisk

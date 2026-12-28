import AdS5CFT4.Moduli.D3ThermalProbeGeometry
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Independent free massive N=4 W multiplet thermal pressure.
Eight bosonic and eight fermionic degrees per real massive short
multiplet; additional charged/color copies multiply this answer.
For the free one-loop gas a true continuum momentum integral has a
Boltzmann envelope. The strong classical D3 probe power-law tail is
thus not an all-coupling free gas identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe.Weak
open Real MeasureTheory Set Filter
open scoped Topology

def energy(m p:ℝ):ℝ:=sqrt (m^2+p^2)
def boltz(k m p:ℝ):ℝ:=exp (-k*energy m p)
def modeB(k m p:ℝ):ℝ:= -log (1-boltz k m p)
def modeF(k m p:ℝ):ℝ:=log (1+boltz k m p)
def integrand(k m p:ℝ):ℝ:=p^2*(8*modeB k m p+8*modeF k m p)
def freePressure(k m:ℝ):ℝ:=1/(2*π^2*k)*∫p in Ioi (0:ℝ),integrand k m p
def envelope(k m p:ℝ):ℝ:=24*exp (-k*m/2)*(p^2*exp (-(k/2)*p))

theorem energy_bounds {m p:ℝ}(hm:0≤m)(hp:0≤p):
    m≤energy m p∧p≤energy m p∧(m+p)/2≤energy m p:=by
  have q:energy m p^2=m^2+p^2:=sq_sqrt (by positivity)
  have n:0≤energy m p:=sqrt_nonneg _
  have h1:m≤energy m p:=by nlinarith
  have h2:p≤energy m p:=by nlinarith
  exact ⟨h1,h2,by linarith⟩

theorem log_bound {q:ℝ}(qp:0≤q)(qhalf:q≤1/2):
    0≤-log (1-q)∧-log (1-q)≤2*q∧0≤log (1+q)∧log (1+q)≤q:=by
  have z:0<1-q:=by linarith
  have p:0<1+q:=by linarith
  refine ⟨?_,?_,log_nonneg (by linarith),?_⟩
  · exact neg_nonneg.mpr (log_nonpos z.le (by linarith))
  · have h:=log_le_sub_one_of_pos (inv_pos.mpr z)
    rw [log_inv] at h
    have e: (1-q)⁻¹-1=q/(1-q):=by field_simp [z.ne'];ring
    rw [e] at h
    apply h.trans
    apply (div_le_iff₀ z).mpr
    nlinarith [mul_nonneg qp (show 0≤1-2*q by linarith)]
  · linarith [log_le_sub_one_of_pos p]

theorem literal_massive_bound {k m p:ℝ}(kp:0<k)(mp:0≤m)(pp:0≤p)
    (large:log 2≤k*m):
    0 ≤ integrand k m p ∧ integrand k m p ≤ envelope k m p:=by
  obtain ⟨e1,_,e2⟩:=energy_bounds mp pp
  have q0:0<boltz k m p:=exp_pos _
  have qhalf:boltz k m p≤1/2:=by
    unfold boltz
    have h:exp (-k*energy m p)≤exp (-(log 2)):=exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left e1 kp.le])
    rw [exp_neg,exp_log (by norm_num)] at h
    simpa [one_div] using h
  have qe:boltz k m p≤exp (-k*m/2)*exp (-(k/2)*p):=by
    unfold boltz
    rw [←exp_add]
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left e2 kp.le])
  obtain ⟨b0,b1,f0,f1⟩:=log_bound q0.le qhalf
  unfold integrand envelope modeB modeF
  constructor
  · exact mul_nonneg (sq_nonneg _) (by linarith)
  · have x:(8*(-log (1-boltz k m p))+8*log (1+boltz k m p))≤24*boltz k m p:=by linarith
    calc _≤p^2*(24*boltz k m p):=mul_le_mul_of_nonneg_left x (sq_nonneg _)
      _≤p^2*(24*(exp (-k*m/2)*exp (-(k/2)*p))):=by gcongr
      _=_:=by ring

theorem exp_radial_integral {k:ℝ}(kp:0<k):
    (∫p in Ioi (0:ℝ),p^2*exp (-(k/2)*p))=16/k^3:=by
  have e:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3) (r:=k/2) (by norm_num) (by positivity)
  norm_num [Real.Gamma_nat_eq_factorial] at e
  have eq:(∫p in Ioi (0:ℝ),p^2*exp (-(k/2)*p))=(∫p in Ioi (0:ℝ),p^2*exp (-(k/2*p))):=
    setIntegral_congr_fun measurableSet_Ioi (fun p _=>by rw [show -(k/2)*p= -(k/2*p) by ring])
  rw [eq,e]
  field_simp [kp.ne'];ring
theorem envelope_integrable {k:ℝ}(kp:0<k)(m:ℝ):
    IntegrableOn (envelope k m) (Ioi 0):=by
  have i:IntegrableOn (fun p:ℝ=>p^2*exp (-(k/2)*p)) (Ioi 0):=by
    apply Integrable.of_integral_ne_zero
    rw [exp_radial_integral kp]
    positivity
  exact i.const_mul _
theorem massive_integrable {k m:ℝ}(kp:0<k)(mp:0≤m)(large:log 2≤k*m):
    IntegrableOn (integrand k m) (Ioi 0):=by
  have m0:Measurable (integrand k m):=by unfold integrand modeB modeF boltz energy;fun_prop
  apply (envelope_integrable kp m).mono' m0.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  obtain ⟨a,b⟩:=literal_massive_bound kp mp hp.le large
  rw [Real.norm_eq_abs,abs_of_nonneg a]
  exact b

theorem actual_pressure_bound {k m:ℝ}(kp:0<k)(mp:0≤m)(large:log 2≤k*m):
    0≤freePressure k m∧freePressure k m≤192/(π^2*k^4)*exp (-k*m/2):=by
  have i:=massive_integrable kp mp large
  have non:0≤∫p in Ioi (0:ℝ),integrand k m p:=by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact (literal_massive_bound kp mp hp.le large).1
  have mm:(∫p in Ioi (0:ℝ),integrand k m p)≤∫p in Ioi (0:ℝ),envelope k m p:=by
    apply integral_mono_ae i (envelope_integrable kp m)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact (literal_massive_bound kp mp hp.le large).2
  have h:∫p in Ioi (0:ℝ),envelope k m p=24*exp (-k*m/2)*(16/k^3):=by
    unfold envelope;rw [integral_const_mul,exp_radial_integral kp]
  unfold freePressure
  rw [h] at mm
  constructor
  · positivity
  · calc _≤1/(2*π^2*k)*(24*exp (-k*m/2)*(16/k^3)):=mul_le_mul_of_nonneg_left mm (by positivity)
      _=_:=by ring

theorem actual_free_W_tail {k:ℝ}(kp:0<k):
    Tendsto (fun m=>m^4*freePressure k m) atTop (𝓝 0):=by
  have z:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (k/2) (by positivity :0<k/2)
  have z':Tendsto (fun m:ℝ=>192/(π^2*k^4)*(m^4*exp (-k*m/2))) atTop (𝓝 0):=by
    have l:=z.const_mul (192/(π^2*k^4))
    simp only [mul_zero] at l
    apply l.congr'
    filter_upwards with m
    change 192/(π^2*k^4)*(m^(4:ℝ)*exp (-(k/2)*m))=_
    rw [show m^(4:ℝ)=m^4 by simpa using rpow_natCast m 4,show -(k/2)*m= -k*m/2 by ring]
  have ev:∀ᶠ m in atTop,0≤freePressure k m∧
      freePressure k m≤192/(π^2*k^4)*exp (-k*m/2):=by
    filter_upwards [eventually_gt_atTop (max (log 2/k) 0)] with m hm
    have m0:=((le_max_right (log 2/k) 0).trans_lt hm).le
    have lm:log 2≤k*m:=by
      have w:log 2/k<m:=(le_max_left _ _).trans_lt hm
      have x:log 2<m*k:=(div_lt_iff₀ kp).mp w
      nlinarith
    exact actual_pressure_bound kp m0 lm
  apply squeeze_zero' _ _ z'
  · filter_upwards [ev] with m h
    positivity [h.1]
  · filter_upwards [ev] with m h
    calc _≤m^4*(192/(π^2*k^4)*exp (-k*m/2)):=mul_le_mul_of_nonneg_left h.2 (by positivity)
      _=_:=by ring
#print axioms literal_massive_bound
#print axioms actual_pressure_bound
#print axioms actual_free_W_tail
end AdS5CFT4.Moduli.ThermalProbe.Weak

import AdS5CFT4.Gauge.GLTurningProfiles
import AdS5CFT4.Gauge.GLTTTrialIntegral
/-! Actual weighted L² finiteness of the smooth static zero
mode. Bound each of the original mixed eigenvalues, rather than
inferring normalizability from δM alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real MeasureTheory Set
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open scoped BigOperators
def norm(H u:ℝ):ℝ:=sum5 (fun i=>(tfield (T H) (Q H) (A H) u i i)^2)
theorem actual_norm(H u:ℝ):norm H u=(T H u)^2+(Q H u)^2+3*(A H u)^2:=by
  norm_num [norm,tfield,eig,sum5,Fin.sum_univ_three]

theorem profile_bounds {H u:ℝ}(hp:0<H)(hu:H<u):
    |T H u|≤3*H^2/(2*u^4)∧|Q H u|≤H^2/u^4∧|A H u|=H^2/(2*u^4):=by
  have up:=hp.trans hu
  have dp:0<u^2+3*H^2:=by positivity
  have D:denom H u=u^4*(u^2+3*H^2):=by unfold denom;ring
  rw [T_closed H up]
  unfold Q A
  rw [D]
  simp only [abs_div]
  rw [abs_neg,abs_of_pos (show 0<3*H^2*(u^2+H^2) by positivity),
    abs_of_pos (show 0<2*u^4*(u^2+3*H^2) by positivity),
    abs_of_nonpos (show -3*H^4≤0 by nlinarith [pow_nonneg hp.le 4]),abs_of_pos (show 0<u^4*(u^2+3*H^2) by positivity),
    abs_of_nonneg (sq_nonneg H),abs_of_pos (show 0<2*u^4 by positivity)]
  constructor
  · apply (div_le_div_iff₀ (by positivity:0<2*u^4*(u^2+3*H^2)) (by positivity:0<2*u^4)).mpr
    nlinarith [show 0≤(2*u^4)*(3*H^2)*(2*H^2) by positivity]
  constructor
  · apply (div_le_div_iff₀ (by positivity:0<u^4*(u^2+3*H^2)) (by positivity:0<u^4)).mpr
    nlinarith [show 0≤u^4*H^2*u^2 by positivity]
  · rfl

theorem actual_weighted_norm_bound {H u:ℝ}(hp:0<H)(hu:H<u):
    0≤u^3*norm H u∧u^3*norm H u≤4*H^4/u^5:=by
  have up:=hp.trans hu
  obtain ⟨a,b,c⟩:=profile_bounds hp hu
  rw [actual_norm]
  constructor
  · positivity
  · have AA:(T H u)^2≤(3*H^2/(2*u^4))^2:=by
      rw [←sq_abs (T H u)];exact pow_le_pow_left₀ (abs_nonneg _) a _
    have BB:(Q H u)^2≤(H^2/u^4)^2:=by
      rw [←sq_abs (Q H u)];exact pow_le_pow_left₀ (abs_nonneg _) b _
    have CC:(A H u)^2=(H^2/(2*u^4))^2:=by rw [←sq_abs (A H u),c]
    have C:u^3*((3*H^2/(2*u^4))^2+(H^2/u^4)^2+3*(H^2/(2*u^4))^2)=4*H^4/u^5:=by
      field_simp [up.ne'];ring
    rw [←C]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem actual_L2 {H:ℝ}(hp:0<H):
    IntegrableOn (fun u=>u^3*norm H u) (Ioi H):=by
  have J:IntegrableOn (fun u:ℝ=>4*H^4*(1/u^5)) (Ioi H):=
    (GLTT.invPow_integrable hp (by norm_num:1<5)).const_mul _
  have M:Measurable (fun u=>u^3*norm H u):=by
    simp_rw [actual_norm]
    unfold T Q A denom
    fun_prop
  apply J.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨lo,hi⟩:=actual_weighted_norm_bound hp hu
  rw [Real.norm_of_nonneg lo]
  convert hi using 1 <;>ring

#print axioms actual_weighted_norm_bound
#print axioms actual_L2
end AdS5CFT4.Gauge.GLTurningTT

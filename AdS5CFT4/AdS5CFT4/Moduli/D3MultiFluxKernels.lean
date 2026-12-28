import AdS5CFT4.Moduli.D3MultiThroatScales
/-! Measured angular kernels for the actual multicentre magnetic
five-form. Near a selected centre, off-centre terms are bounded
by their true Euclidean separation; in the far scaling each
translated angular position stays uniformly away from zero.
These estimates support honest dominated flux limits. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Set Metric MeasureTheory
open scoped BigOperators Topology

def angularKernel(gs C:ℝ)(w:D3Transverse)(ω:FiveSphere):ℝ:=
    (4*C/gs)*inner ℝ w (ω:D3Transverse)/‖w‖^6

theorem transverseDot_inner(u v:D3Transverse):transverseDot u v=inner ℝ u v:=by
  rw [PiLp.inner_apply];simp [transverseDot,Real.inner_apply,mul_comm]

theorem bound_kernel(gs C:ℝ){w:D3Transverse}(wn:w≠0)(ω:FiveSphere):
    |angularKernel gs C w ω|≤|4*C/gs|/‖w‖^5:=by
  have hp:0<‖w‖:=norm_pos_iff.mpr wn
  have ip:|inner ℝ w (ω:D3Transverse)|≤‖w‖:=by
    simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm w (ω:D3Transverse)
  unfold angularKernel
  rw [abs_div,abs_mul,abs_of_nonneg (pow_nonneg hp.le 6)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ip (abs_nonneg _)) (pow_nonneg hp.le 6)).trans_eq ?_
  field_simp [hp.ne'] <;>ring

theorem near_distance(d:D3Transverse){e:ℝ}(ep:0≤e)(small:e≤‖d‖/2)(ω:FiveSphere):
    ‖d‖/2≤‖d+e • (ω:D3Transverse)‖:=by
  have h:‖d‖≤‖d+e • (ω:D3Transverse)‖+e:=by
    calc
      _=‖(d+e • (ω:D3Transverse))-e • (ω:D3Transverse)‖:=by rw [add_sub_cancel_right]
      _≤‖d+e • (ω:D3Transverse)‖+‖e • (ω:D3Transverse)‖:=norm_sub_le _ _
      _=_:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ep,norm_eq_of_mem_sphere,mul_one]
  linarith

theorem far_distance(p:D3Transverse){e:ℝ}(ep:0≤e)(small:e≤1/(2*(1+‖p‖)))(ω:FiveSphere):
    1/2≤‖(ω:D3Transverse)-e • p‖:=by
  have s:e*(2*(1+‖p‖))≤1:=(le_div_iff₀ (by positivity)).mp small
  have h:1≤‖(ω:D3Transverse)-e • p‖+e*‖p‖:=by
    calc
      _=‖((ω:D3Transverse)-e • p)+e • p‖:=by rw [sub_add_cancel,norm_eq_of_mem_sphere]
      _≤‖(ω:D3Transverse)-e • p‖+‖e • p‖:=norm_add_le _ _
      _=_:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ep]
  linarith only [s,h,ep,show e*(2*(1+‖p‖))=2*e+2*(e*‖p‖) by ring]

def nearCross(gs C:ℝ)(d:D3Transverse)(e:ℝ)(ω:FiveSphere):ℝ:=
    e^5*angularKernel gs C (d+e • (ω:D3Transverse)) ω
def farCross(gs C:ℝ)(p:D3Transverse)(e:ℝ)(ω:FiveSphere):ℝ:=
    angularKernel gs C ((ω:D3Transverse)-e • p) ω

theorem near_bound(gs C:ℝ){d:D3Transverse}(dn:d≠0){e:ℝ}(ep:0<e)
    (small:e≤‖d‖/2)(ω:FiveSphere):
    |nearCross gs C d e ω|≤|4*C/gs|:=by
  let w:=d+e • (ω:D3Transverse)
  have h:‖d‖/2≤‖w‖:=near_distance d ep.le small ω
  have wp:0<‖w‖:=lt_of_lt_of_le (by positivity:0<‖d‖/2) h
  have le:e^5≤‖w‖^5:=pow_le_pow_left₀ ep.le (small.trans h) _
  unfold nearCross
  change |e^5*angularKernel gs C w ω|≤_
  rw [abs_mul,abs_of_nonneg (pow_nonneg ep.le 5)]
  calc
    _≤e^5*(|4*C/gs|/‖w‖^5):=mul_le_mul_of_nonneg_left (bound_kernel gs C (norm_pos_iff.mp wp) ω) (pow_nonneg ep.le _)
    _=|4*C/gs| * (e^5/‖w‖^5):=by ring
    _≤|4*C/gs| * 1:=mul_le_mul_of_nonneg_left ((div_le_one (pow_pos wp _)).mpr le) (abs_nonneg _)
    _=_:=by ring

theorem far_bound(gs C:ℝ)(p:D3Transverse){e:ℝ}(ep:0<e)
    (small:e≤1/(2*(1+‖p‖)))(ω:FiveSphere):
    |farCross gs C p e ω|≤32 * |4*C/gs|:=by
  let w:=(ω:D3Transverse)-e • p
  have h:1/2≤‖w‖:=far_distance p ep.le small ω
  have wp:0<‖w‖:=lt_of_lt_of_le (by norm_num) h
  unfold farCross
  change |angularKernel gs C w ω|≤_
  refine (bound_kernel gs C (norm_pos_iff.mp wp) ω).trans ?_
  have le:(1/2:ℝ)^5≤‖w‖^5:=pow_le_pow_left₀ (by norm_num) h _
  calc
    _≤|4*C/gs|/(1/2:ℝ)^5:=div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) le
    _=_:=by norm_num;ring

theorem kernel_measurable(gs C:ℝ)(f:FiveSphere→D3Transverse)(hf:Continuous f):
    Measurable (fun ω=>angularKernel gs C (f ω) ω):=by
  unfold angularKernel
  fun_prop

theorem near_cross_limit(gs C:ℝ)(d:D3Transverse)(dn:d≠0)(ω:FiveSphere):
    Tendsto (fun e:ℝ=>nearCross gs C d e ω) (𝓝[>]0) (𝓝 0):=by
  have c:ContinuousAt (fun e=>nearCross gs C d e ω) 0:=by
    unfold nearCross angularKernel
    fun_prop (disch:=simp [dn])
  simpa [nearCross] using c.continuousWithinAt (s:=Ioi 0) |>.tendsto

theorem far_cross_limit(gs C:ℝ)(p:D3Transverse)(ω:FiveSphere):
    Tendsto (fun e:ℝ=>farCross gs C p e ω) (𝓝[>]0) (𝓝 (4*C/gs)):=by
  have c:ContinuousAt (fun e=>farCross gs C p e ω) 0:=by
    unfold farCross angularKernel
    fun_prop (disch:=simp [norm_eq_of_mem_sphere])
  simpa [farCross,angularKernel,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] using
    c.continuousWithinAt (s:=Ioi 0) |>.tendsto

theorem own_flux_kernel(gs C:ℝ){e:ℝ}(ep:0<e)(ω:FiveSphere):
    e^5*angularKernel gs C (e • (ω:D3Transverse)) ω=4*C/gs:=by
  unfold angularKernel
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos ep]
  simp only [norm_eq_of_mem_sphere,one_pow,mul_one]
  field_simp [ep.ne'] <;>ring

theorem far_flux_scaling(gs C:ℝ)(p:D3Transverse){e:ℝ}(ep:0<e)(ω:FiveSphere):
    (e⁻¹)^5*angularKernel gs C (e⁻¹ • (ω:D3Transverse)-p) ω=farCross gs C p e ω:=by
  have E:e⁻¹ • (ω:D3Transverse)-p=e⁻¹ • ((ω:D3Transverse)-e • p):=by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ ep.ne',one_smul]
  rw [E]
  unfold angularKernel farCross angularKernel
  rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),mul_pow]
  let w:=(ω:D3Transverse)-e • p
  change e⁻¹^5*((4*C/gs)*(e⁻¹*inner ℝ w (ω:D3Transverse))/(e⁻¹^6*‖w‖^6))=
    (4*C/gs)*inner ℝ w (ω:D3Transverse)/‖w‖^6
  by_cases h:w=0
  · simp [h]
  · field_simp [ep.ne',(norm_pos_iff.mpr h).ne'] <;>ring

#print axioms near_bound
#print axioms far_bound
#print axioms near_cross_limit
#print axioms far_flux_scaling
end AdS5CFT4.Moduli.Multi

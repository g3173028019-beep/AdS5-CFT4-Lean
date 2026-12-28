import AdS5CFT4.Localization.SurfaceDisplacementKernel
import AdS5CFT4.Localization.SurfaceDisplacementGraph
import AdS5CFT4.Localization.SurfaceReplicaDictionary
import Mathlib.MeasureTheory.Integral.PeakFunction
/-! # True normalizable transverse shape source and d₁ at classical D3 order
Compute the genuine 2d-plane mass of the weighted Poisson kernel and
its approximate-identity action on integrable continuous boundary
shapes. This fixes the factor 2/π independently of the separated
normal flux; at x≠0 the flux is 8/(π|x|⁶), not a contact term. The
classical displacement generating functional is the negative
renormalized probe area, with the actual weighted normal derivative.
Given the conformal displacement/Weyl Ward normalization
d₁=3π² C_D/4, the independent flux gives d₁=6N at the zero-residue
classical probe order. This is not a full interacting finite-N result.
-/
open Real Complex MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceDisplacementSource
open SurfaceDisplacementKernel SurfaceSphereAnomaly
def rad(b r:ℝ):ℝ:=r/(r^2+b)^3
def antider(b r:ℝ):ℝ:= -1/(4*(r^2+b)^2)
theorem deriv_rad {b:ℝ}(B:0 < b)(r:ℝ):HasDerivAt (antider b) (rad b r) r:=by
  have Q:0 < r^2+b:=by positivity
  have D:HasDerivAt (fun t:ℝ ↦4*(t^2+b)^2) (16*r*(r^2+b)) r:=by
    convert ((((hasDerivAt_id r).pow 2).add_const b).pow 2).const_mul 4 using 1
    · funext t;simp [Pi.pow_apply,id_eq,mul_comm]
    · simp [id_eq,Pi.pow_apply] <;>ring
  unfold antider rad
  convert (hasDerivAt_const r (-1:ℝ)).fun_div D (show 4*(r^2+b)^2≠0 by positivity) using 1
  field_simp [Q.ne'] <;>ring
theorem integral_rad {b:ℝ}(B:0 < b):(∫r in Ioi (0:ℝ),rad b r)=1/(4*b^2):=by
  have U:Tendsto (fun r:ℝ ↦r^2+b) atTop atTop:=
    tendsto_atTop_add_const_right _ b (tendsto_pow_atTop (by decide : 2≠0))
  have V:= (tendsto_pow_atTop (by decide : 2≠0)).comp U
  have W:=V.const_mul_atTop (by norm_num : (0:ℝ) < 4)
  have T:Tendsto (antider b) atTop (𝓝 0):=by
    unfold antider
    exact tendsto_const_nhds.div_atTop W
  have I:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun x _ ↦deriv_rad B x)
    (fun x hx ↦by have X:0 ≤ x:=hx.out.le;unfold rad;positivity) T
  have E:0-antider b 0=1/(4*b^2):=by unfold antider;norm_num <;>ring
  rwa [E] at I
def planeKernel(b:ℝ)(w:ℂ):ℝ:=1/(‖w‖^2+b)^3
theorem plane_mass {b:ℝ}(B:0 < b):(∫w:ℂ,planeKernel b w)=π/(2*b^2):=by
  rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g:=fun p:ℝ×ℝ ↦rad b p.1*(1:ℝ)) (by intro p hp;simp [planeKernel,rad,Complex.norm_polarCoord_symm,abs_of_pos hp.1.out,smul_eq_mul,div_eq_mul_inv])]
  rw [Measure.volume_eq_prod,setIntegral_prod_mul (rad b) (fun _ ↦(1:ℝ)),integral_rad B]
  simp [Real.volume_real_Ioo_of_le (by linarith [pi_pos]: -π≤π)]
  field_simp [B.ne'] <;>ring
def density(z:ℝ)(w:ℂ):ℝ:=2/π*z^4*planeKernel (z^2) w
theorem density_actual(z:ℝ)(w:ℂ):density z w=(2/π)*K z w.re w.im:=by
  unfold density planeKernel K S
  have Q:‖w‖^2=w.re^2+w.im^2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
  rw [Q]
  rw [show w.re^2+w.im^2+z^2=z^2+w.re^2+w.im^2 by ring]
  ring
theorem density_mass {z:ℝ}(Z:0 < z):(∫w:ℂ,density z w)=1:=by
  unfold density
  rw [integral_const_mul,plane_mass (show 0 < z^2 by positivity)]
  field_simp [Z.ne',pi_ne_zero] <;>ring
theorem density_nonneg(z:ℝ)(w:ℂ):0 ≤ density z w:=by unfold density planeKernel;positivity
theorem density_tail:
    Tendsto (fun w:ℂ ↦‖w‖^Module.finrank ℝ ℂ*density 1 w) (Bornology.cobounded ℂ) (𝓝 0):=by
  have T:Tendsto (fun r:ℝ ↦(r^2+1)^2) atTop atTop:=
    (tendsto_pow_atTop (by decide : 2≠0)).comp (tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by decide : 2≠0)))
  have V:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp T).comp (tendsto_norm_cobounded_atTop (E:=ℂ))
  have W:=V.const_mul (2/π:ℝ)
  simp only [mul_zero,Function.comp_def] at W
  apply squeeze_zero (fun _ ↦mul_nonneg (by positivity) (density_nonneg _ _)) _ W
  intro w
  rw [Complex.finrank_real_complex]
  unfold density planeKernel
  norm_num
  have P:0 < ‖w‖^2+1:=by positivity
  have E:‖w‖^2*(2/π*(1/(‖w‖^2+1)^3))≤2/π*((‖w‖^2+1)^2)⁻¹:=by
    apply le_of_sub_nonneg
    have Q:2/π*((‖w‖^2+1)^2)⁻¹-‖w‖^2*(2/π*(1/(‖w‖^2+1)^3))=2/(π*(‖w‖^2+1)^3):=by
      field_simp [P.ne',pi_ne_zero] <;>ring
    rw [Q];positivity
  simpa only [one_div] using E
theorem peak_form {z:ℝ}(Z:0 < z)(w:ℂ):
    (z⁻¹)^2*density 1 ((z⁻¹) • w)=density z w:=by
  unfold density planeKernel
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Z)]
  norm_num
  have B:‖w‖^2+z^2≠0:=by positivity
  have Q:(z⁻¹*‖w‖)^2+1=(‖w‖^2+z^2)/z^2:=by field_simp [Z.ne'] <;>ring
  rw [Q]
  field_simp [Z.ne',B,pi_ne_zero] <;>ring
theorem actual_source(f:ℂ→ℝ)(I:Integrable f)(H:ContinuousAt f 0):
    Tendsto (fun z:ℝ ↦∫w:ℂ,density z w*f w) (𝓝[>] 0) (𝓝 (f 0)):=by
  have T:=tendsto_integral_comp_smul_smul_of_integrable
    (φ:=density 1) (fun w ↦density_nonneg 1 w) (density_mass (by norm_num : (0:ℝ)<1)) density_tail I H
  have A:=T.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  simp only [Complex.finrank_real_complex,Function.comp_def,smul_eq_mul] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  apply integral_congr_ae
  filter_upwards [] with w
  rw [peak_form Z w]
theorem normalized_flux {x y:ℝ}(R:0 < x^2+y^2):
    Tendsto (fun z ↦(2/π)*flux z x y) (𝓝[>] 0) (𝓝 (8/(π*(x^2+y^2)^3))):=by
  have E:(2/π)*(4/(x^2+y^2)^3)=8/(π*(x^2+y^2)^3):=by
    field_simp [pi_ne_zero,R.ne'] <;>ring
  rw [←E]
  exact (separated_flux R).const_mul (2/π:ℝ)
def CD(T:ℝ):ℝ:=8*T/π
def d₁(T:ℝ):ℝ:=3*π^2/4*CD T
theorem physical_response(T:ℝ)(w:ℂ)(W:w≠0):
    Tendsto (fun z:ℝ ↦T/z^3*deriv (fun u ↦density u w) z) (𝓝[>] 0) (𝓝 (CD T/‖w‖^6)):=by
  have Q:‖w‖^2=w.re^2+w.im^2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
  have R:0 < w.re^2+w.im^2:=by rw [←Q];exact sq_pos_of_pos (norm_pos_iff.mpr W)
  have E:8/(π*(w.re^2+w.im^2)^3)*T=CD T/‖w‖^6:=by
    unfold CD;rw [←Q]
    rw [show (‖w‖^2)^3=‖w‖^6 by ring]
    ring
  have A:=(normalized_flux R).mul_const T
  rw [E] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  have Z':0 < z:=Z
  simp_rw [density_actual]
  rw [((dz Z' w.re w.im).const_mul (2/π)).deriv,flux,(dz Z' w.re w.im).deriv]
  ring
theorem probe_d₁(N:ℕ){L T3:ℝ}(F:T3*L^4=(N:ℝ)/(2*π^2)):
    d₁ (2*π*T3*L^4)=6*(N:ℝ):=by
  unfold d₁ CD
  calc _=12*π^2*(T3*L^4):=by field_simp [pi_ne_zero] <;>ring
       _=_:=by rw [F];field_simp [pi_ne_zero] <;>ring
theorem all_three(N:ℕ){L T3:ℝ}(F:T3*L^4=(N:ℝ)/(2*π^2)):
    d₁ (2*π*T3*L^4)=bProbe (2*π*L*T3) L:=by rw [probe_d₁ N F,D3b N F]
theorem triple_match(N:ℕ){L T3 d:ℝ}(F:T3*L^4=(N:ℝ)/(2*π^2))
    (E:SurfaceModularLog.entropy_log (bProbe (2*π*L*T3) L) d=4*(N:ℝ)/3):
    d₁ (2*π*T3*L^4)=bProbe (2*π*L*T3) L ∧ d=bProbe (2*π*L*T3) L:=by
  exact ⟨all_three N F,by rw [D3b N F];exact SurfaceReplicaDictionary.unique_d₂ F E⟩
#print axioms physical_response
#print axioms triple_match
#print axioms plane_mass
#print axioms actual_source
#print axioms normalized_flux
#print axioms all_three
end AdS5CFT4.Localization.SurfaceDisplacementSource

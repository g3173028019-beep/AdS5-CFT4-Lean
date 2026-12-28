import AdS5CFT4.Protected.BFSourceMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A normalized logarithmic BF source and its actual separated-point response
Convolving the positive z²/(2π²(z²+|x−y|²)²) kernel with a compactly supported
Lipschitz source yields the prescribed coefficient of z² log(1/z). This tests
the source independently of the response. The canonical antisymmetrized bulk
flux then gives 1/(2π² |x−y|⁴) with unit kinetic coefficient in this convention.
Only separated points; no hidden contact terms or IIB normalizations. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BF
open MeasureTheory Set Metric Filter Real
open scoped Topology

def propagator (z q:ℝ) := z^2/(2*π^2)*(z^2+q)⁻¹^2
def sourceMode (z:ℝ) := -z^2*log z
def field (f:E4→ℝ) (x:E4) (z:ℝ) := ∫ u:E4,propagator z (‖u‖^2)*f (x+u)
private def err (f:E4→ℝ) (x:E4) (z R:ℝ) :=
  ∫ u in ball (0:E4) R,rho z ‖u‖*(f (x+u)-f x)

private lemma local_int {f:E4→ℝ} (h:Continuous f) (R:ℝ) : IntegrableOn f (ball 0 R) :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

private lemma error_bound {L:NNReal} {f:E4→ℝ} (hf:LipschitzWith L f) (x:E4)
    {R z:ℝ} (hR:0<R) (hz:0<z) :
    ‖err f x z R‖ ≤ (L:ℝ)*(2*π^2*R) := by
  have hc : Continuous (fun u:E4=>rho z ‖u‖) := by unfold rho;fun_prop (disch:=first | positivity | (intro s;positivity))
  have cf : Continuous (fun u:E4=>rho z ‖u‖*(f (x+u)-f x)) :=
    hc.mul ((hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)
  have cm : Continuous (fun u:E4=>(L:ℝ)*(‖u‖*rho z ‖u‖)) := continuous_const.mul (continuous_norm.mul hc)
  have e (u:E4): ‖rho z ‖u‖*(f (x+u)-f x)‖ ≤ (L:ℝ)*(‖u‖*rho z ‖u‖) := by
    have H := hf.dist_le_mul (x+u) x
    rw [Real.dist_eq,dist_eq_norm,add_sub_cancel_left] at H
    have pos : 0≤rho z ‖u‖:=sq_nonneg _
    rw [norm_mul,Real.norm_of_nonneg pos,Real.norm_eq_abs]
    calc _ ≤ rho z ‖u‖*((L:ℝ)*‖u‖) := mul_le_mul_of_nonneg_left H pos
         _ = _ := by ring
  calc _≤∫ u in ball (0:E4) R,‖rho z ‖u‖*(f (x+u)-f x)‖ := norm_integral_le_integral_norm _
       _≤∫ u in ball (0:E4) R,(L:ℝ)*(‖u‖*rho z ‖u‖) :=
         setIntegral_mono_on (local_int cf.norm R) (local_int cm R) measurableSet_ball (fun u _=>e u)
       _≤_ := by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (first_moment hz hR) L.2

theorem source_recovery {L:NNReal} {f:E4→ℝ} (hf:LipschitzWith L f) (x:E4) {R:ℝ} (hR:0<R)
    (hs : ∀ u:E4, R≤‖u‖→f (x+u)=0) :
    Tendsto (fun z=>field f x z/sourceMode z) (𝓝[>] 0) (𝓝 (f x)) := by
  let A:=2*π^2
  have hA : 0<A := by dsimp [A];positivity
  have invlim : Tendsto (fun z:ℝ=>(A*(-log z))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_inv_rev] using inv_log_limit.mul_const A⁻¹
  have small : Tendsto (fun z=>err f x z R/(A*(-log z))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have H := invlim.norm.const_mul ((L:ℝ)*(2*π^2*R))
    rw [norm_zero,mul_zero] at H
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ H
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_right (error_bound hf x hR (show 0<z from hz)) (norm_nonneg ((A*(-log z))⁻¹))
  have H := ((normalized_mass hR).mul_const (f x)).add small
  rw [one_mul,add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp : 0<z:=hz
  have Hc : Continuous (fun u:E4=>rho z ‖u‖) := by unfold rho;fun_prop (disch:=first | positivity | (intro s;positivity))
  have Hf := hf.continuous.comp (continuous_const.add continuous_id : Continuous fun u:E4=>x+u)
  have crop : (∫ u:E4,rho z ‖u‖*f (x+u))=∫ u in ball 0 R,rho z ‖u‖*f (x+u) := by
    symm;apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu;rw [hs u (by simpa using hu),mul_zero]
  have diff : err f x z R=(∫ u in ball 0 R,rho z ‖u‖*f (x+u))-mass z R*f x := by
    have h1 : IntegrableOn (fun u:E4=>rho z ‖u‖*f (x+u)) (ball 0 R):=local_int (Hc.mul Hf) R
    have h2 : IntegrableOn (fun u:E4=>rho z ‖u‖*f x) (ball 0 R):=local_int (Hc.mul continuous_const) R
    unfold err mass;simp_rw [mul_sub];rw [integral_sub h1 h2,integral_mul_const]
  have actual : field f x z=z^2/A*(∫ u:E4,rho z ‖u‖*f (x+u)) := by
    unfold field;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with u
    unfold propagator rho A;ring
  rw [actual,crop,diff,sourceMode]
  dsimp [A];field_simp [hp.ne',pi_pos.ne'] <;> ring

theorem source_derivative {z:ℝ} (hz:0<z) : HasDerivAt sourceMode (-(2*z*log z+z)) z := by
  have H := (hasDerivAt_pow 2 z).neg.mul (Real.hasDerivAt_log hz.ne')
  unfold sourceMode;convert H using 1 <;> first | rfl | (simp;field_simp;ring)

theorem propagator_derivative {z q:ℝ} (hz:0<z) (hq:0≤q) :
    HasDerivAt (fun t=>propagator t q)
      ((2*z/(z^2+q)^2-4*z^3/(z^2+q)^3)/(2*π^2)) z := by
  have hD : 0<z^2+q:=by positivity
  have H := ((hasDerivAt_pow 2 z).div_const (2*π^2)).mul
    ((((hasDerivAt_pow 2 z).add_const q).inv hD.ne').pow 2)
  unfold propagator;convert H using 1 <;> first | rfl | (simp;field_simp [hD.ne',pi_pos.ne'];ring)

def flux (z q:ℝ) := (z^3)⁻¹ * (sourceMode z * deriv (fun t=>propagator t q) z-
      deriv sourceMode z * propagator z q)
theorem flux_formula {z q:ℝ} (hz:0<z) (hq:0≤q) :
    flux z q = (1 + (4*(log z*z^2))/(z^2+q))/(2*π^2*(z^2+q)^2) := by
  rw [flux,(source_derivative hz).deriv,(propagator_derivative hz hq).deriv,sourceMode,propagator]
  have hD : 0<z^2+q:=by positivity
  field_simp [hz.ne',hD.ne',pi_pos.ne'];ring

theorem separated_response {x y:E4} (h:x≠y) :
    Tendsto (fun z=>flux z (dist x y^2)) (𝓝[>] 0) (𝓝 (1/(2*π^2*dist x y^4))) := by
  let q:=dist x y^2
  have hq : 0<q:=sq_pos_of_pos (dist_pos.mpr h)
  have zz : Tendsto (fun z:ℝ=>z^2+q) (𝓝[>] 0) (𝓝 q) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)) : Tendsto id _ (𝓝 (0:ℝ))).pow 2).add_const q
  have H:=tendsto_log_mul_rpow_nhdsGT_zero (r:=2) (by norm_num)
  rw [show (fun z:ℝ=>log z*z^(2:ℝ))=(fun z:ℝ=>log z*z^2) by simp] at H
  have E:= (tendsto_const_nhds (x:=(1:ℝ)) |>.add ((H.const_mul 4).div zz hq.ne')).div
    ((zz.pow 2).const_mul (2*π^2)) (by positivity)
  simp only [mul_zero,zero_div,add_zero] at E
  have q4 : q^2=dist x y^4:=by dsimp [q];ring
  rw [←q4]
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (flux_formula hz hq.le).symm

end AdS5CFT4.Protected.Witten.BF
#print axioms AdS5CFT4.Protected.Witten.BF.source_recovery
#print axioms AdS5CFT4.Protected.Witten.BF.separated_response

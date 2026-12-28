import AdS5CFT4.Moduli.D3ShellPolarMeasure
import AdS5CFT4.Moduli.D3ShellAngular
import AdS5CFT4.Moduli.D3MultiThroatScales

/-! Actual spherical mean of the six-dimensional D3 harmonic Green
function, retaining the integrable equal-radius singularity. This is
only the angular singlet harmonic; it cannot recover angular positions
or assert a consistent five-dimensional truncation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open MeasureTheory Set Filter Metric Real Finset
open scoped ENNReal BigOperators
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def axialG(t x:ℝ):ℝ:=1/(1-2*t*x+t^2)^2
theorem axialG_meas(t:ℝ):Measurable (axialG t):=by unfold axialG;fun_prop
theorem axialG_nonneg(t x:ℝ):0≤axialG t x:=by unfold axialG;positivity

private theorem kernel_int {t:ℝ}(tp:0≤t)(tl:t≤1):
    IntervalIntegrable (kernel t) volume 0 π:=by
  rcases lt_or_eq_of_le tl with h|rfl
  · have D(θ:ℝ):0<1-2*t*cos θ+t^2:=by
      have L:cos θ≤1:=cos_le_one _
      have E:0<(1-t)^2:=sq_pos_of_ne_zero (by linarith)
      nlinarith [mul_nonneg tp (sub_nonneg.mpr L)]
    have C:Continuous (kernel t):=by
      unfold kernel
      exact (continuous_sin.pow 4).div (by fun_prop) (fun θ=>pow_ne_zero 2 (D θ).ne')
    exact C.intervalIntegrable ..
  · exact edge_integrable

theorem angularMoment_kernel {t:ℝ}(tp:0≤t)(tl:t≤1):
    angularMoment (fun x=>ENNReal.ofReal (axialG t x))=ENNReal.ofReal (3*π/8):=by
  unfold angularMoment
  have E(θ:ℝ):ENNReal.ofReal (sin θ^4)*ENNReal.ofReal (axialG t (cos θ))=
    ENNReal.ofReal (kernel t θ):=by
    rw [←ENNReal.ofReal_mul (by positivity :0≤sin θ^4)]
    unfold kernel axialG
    ring
  simp_rw [E]
  have I:IntegrableOn (kernel t) (Ioo 0 π):=
    (kernel_int tp tl).1.mono_set Ioo_subset_Ioc_self
  rw [←ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ (fun θ=>by unfold kernel;positivity)),
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le Real.pi_pos.le]
  rcases lt_or_eq_of_le tl with h|rfl
  · rw [interior_shell_integral tp h]
  · rw [edge_shell_integral]

theorem angularMoment_one:angularMoment (fun _=>1)=ENNReal.ofReal (3*π/8):=by
  have E: (fun x:ℝ=>ENNReal.ofReal (axialG 0 x))=fun _=>1:=by funext x;simp [axialG]
  rw [←E,angularMoment_kernel (by norm_num) (by norm_num)]

theorem axial_kernel_lintegral(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t≤1):
    (∫⁻ω:FiveSphere,ENNReal.ofReal (axialG t (inner ℝ u ω.val)) ∂sphereMeasure)=
      sphereMeasure univ:=by
  rw [actual_sphere_angular_measure u un _ ((axialG_meas t).ennreal_ofReal),
      angularMoment_kernel tp tl,←angularMoment_one,
      ←actual_sphere_angular_measure u un (fun _=>1) measurable_const]
  simp

def unitGreen(t:ℝ)(u:D3Transverse)(ω:FiveSphere):ℝ:=1/‖ω.val-t • u‖^4
theorem unitGreen_eq {t:ℝ}(tp:0≤t)(u:D3Transverse)(un:‖u‖=1)(ω:FiveSphere):
    unitGreen t u ω=axialG t (inner ℝ u ω.val):=by
  unfold unitGreen axialG
  have S: ‖ω.val-t • u‖^2=1-2*t*inner ℝ u ω.val+t^2:=by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg tp,
      mem_sphere_zero_iff_norm.mp ω.property,un,real_inner_smul_right,real_inner_comm u ω.val]
    ring
  rw [show ‖ω.val-t • u‖^4=(‖ω.val-t • u‖^2)^2 by ring,S]

theorem actual_unit_shell(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t≤1):
    Integrable (unitGreen t u) sphereMeasure ∧
    (∫ω:FiveSphere,unitGreen t u ω ∂sphereMeasure)=π^3:=by
  have E:unitGreen t u=(fun ω:FiveSphere=>axialG t (inner ℝ u ω.val)):=funext (unitGreen_eq tp u un)
  rw [E]
  have M:Measurable (fun ω:FiveSphere=>axialG t (inner ℝ u ω.val)):=
    (axialG_meas t).comp (by fun_prop)
  have N:0≤ᵐ[sphereMeasure] fun ω:FiveSphere=>axialG t (inner ℝ u ω.val):=
    ae_of_all _ (fun ω=>axialG_nonneg t _)
  have H:=axial_kernel_lintegral u un tp tl
  have I:Integrable (fun ω:FiveSphere=>axialG t (inner ℝ u ω.val)) sphereMeasure:=
    ⟨M.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal N).mpr (by rw [H];exact measure_lt_top _ _)⟩
  refine ⟨I,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae N M.aestronglyMeasurable,H]
  exact fiveSphere_area

def shellGreen(r:ℝ)(p:D3Transverse)(ω:FiveSphere):ℝ:=1/‖r • ω.val-p‖^4

private theorem shellGreen_scaled {r:ℝ}(rp:0<r)(p:D3Transverse)(pn:p≠0)(ω:FiveSphere):
    shellGreen r p ω=(1/(max r ‖p‖)^4)*unitGreen (min r ‖p‖/max r ‖p‖)
      (‖p‖⁻¹ • p) ω:=by
  let d:=‖p‖
  let u:=d⁻¹ • p
  have dp:0<d:=norm_pos_iff.mpr pn
  have un:‖u‖=1:=by unfold u;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp)];exact inv_mul_cancel₀ dp.ne'
  have pEq:p=d • u:=by unfold u;rw [smul_smul,mul_inv_cancel₀ dp.ne',one_smul]
  have E(a b:ℝ):‖a • ω.val-b • u‖^2=a^2-2*a*b*inner ℝ u ω.val+b^2:=by
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp ω.property,un,real_inner_smul_left,real_inner_smul_right,real_inner_comm u ω.val]
    simp [sq_abs];ring
  change 1/‖r • ω.val-p‖^4=1/(max r d)^4*unitGreen (min r d/max r d) u ω
  by_cases h:r≤d
  · rw [max_eq_right h,min_eq_left h,pEq]
    change 1/‖r • ω.val-d • u‖^4=1/d^4*unitGreen (r/d) u ω
    have J:r • ω.val-d • u=d • ((r/d) • ω.val-u):=by
      rw [smul_sub]
      have M:d • ((r/d) • ω.val)=r • ω.val:=by rw [smul_smul,←mul_div_assoc,mul_div_cancel_left₀ r dp.ne']
      rw [M]
    have F:‖(r/d) • ω.val-u‖^2=‖ω.val-(r/d) • u‖^2:=by
      have A:=E (r/d) 1;have B:=E 1 (r/d);simp only [one_smul] at A B
      rw [A,B];ring
    rw [J,norm_smul,Real.norm_eq_abs,abs_of_pos dp,mul_pow]
    unfold unitGreen
    rw [show ‖(r/d) • ω.val-u‖^4=(‖(r/d) • ω.val-u‖^2)^2 by ring,F,
      show (‖ω.val-(r/d) • u‖^2)^2=‖ω.val-(r/d) • u‖^4 by ring]
    simp [div_eq_mul_inv,mul_inv_rev]
    ring
  · have h':d≤r:=le_of_not_ge h
    rw [max_eq_left h',min_eq_right h',pEq]
    change 1/‖r • ω.val-d • u‖^4=1/r^4*unitGreen (d/r) u ω
    have J:r • ω.val-d • u=r • (ω.val-(d/r) • u):=by
      rw [smul_sub]
      have M:r • ((d/r) • u)=d • u:=by rw [smul_smul,←mul_div_assoc,mul_div_cancel_left₀ d rp.ne']
      rw [M]
    rw [J,norm_smul,Real.norm_eq_abs,abs_of_pos rp,mul_pow]
    unfold unitGreen
    simp [div_eq_mul_inv,mul_inv_rev]
    ring

theorem actual_shell_green {r:ℝ}(rp:0<r)(p:D3Transverse):
    Integrable (shellGreen r p) sphereMeasure ∧
    (∫ω:FiveSphere,shellGreen r p ω ∂sphereMeasure)=π^3/(max r ‖p‖)^4:=by
  by_cases pn:p=0
  · subst p
    have E:∀ω:FiveSphere,shellGreen r 0 ω=1/r^4:=by
      intro ω;unfold shellGreen
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos rp,mem_sphere_zero_iff_norm.mp ω.property]
    rw [show shellGreen r 0=(fun _=>1/r^4) from funext E]
    rw [norm_zero,max_eq_left rp.le,integral_const,smul_eq_mul,fiveSphere_area]
    exact ⟨integrable_const _,by ring⟩
  · let d:=‖p‖
    have dp:0<d:=norm_pos_iff.mpr pn
    let u:=d⁻¹ • p
    have un:‖u‖=1:=by unfold u;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp)];exact inv_mul_cancel₀ dp.ne'
    have mp:0<max r d:=rp.trans_le (le_max_left _ _)
    have tp:0≤min r d/max r d:=div_nonneg (le_min rp.le dp.le) mp.le
    have tl:min r d/max r d≤1:=(div_le_one mp).mpr (min_le_max)
    have J:=actual_unit_shell u un tp tl
    have E:shellGreen r p=(fun ω=>1/(max r d)^4*unitGreen (min r d/max r d) u ω):=funext (shellGreen_scaled rp p pn)
    rw [E]
    constructor
    · exact J.1.const_mul _
    · rw [integral_const_mul,J.2]
      ring

theorem actual_multicentre_shell_mean {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    {r:ℝ}(rp:0<r):
    Integrable (fun ω:FiveSphere=>multiWarp h P Q (r • ω.val)) sphereMeasure ∧
    (∫ω:FiveSphere,multiWarp h P Q (r • ω.val) ∂sphereMeasure)=
      π^3*(h+∑i:Fin K,Q i/(max r ‖P i‖)^4):=by
  have E:(fun ω:FiveSphere=>multiWarp h P Q (r • ω.val))=
      (fun ω:FiveSphere=>h+∑i:Fin K,Q i*shellGreen r (P i) ω):=by
    funext ω
    simp [multiWarp,shellGreen,div_eq_mul_inv]
  have ig(i:Fin K):Integrable (fun ω:FiveSphere=>Q i*shellGreen r (P i) ω) sphereMeasure:=
    (actual_shell_green rp (P i)).1.const_mul _
  have iS:Integrable (fun ω:FiveSphere=>∑i:Fin K,Q i*shellGreen r (P i) ω) sphereMeasure:=
    integrable_finsetSum univ (fun i _=>ig i)
  rw [E]
  constructor
  · exact (integrable_const h).add iS
  · rw [integral_add (integrable_const h) iS,integral_finsetSum univ (fun i _=>ig i)]
    simp_rw [integral_const_mul,(actual_shell_green rp (P _)).2]
    rw [integral_const,smul_eq_mul,fiveSphere_area,mul_add,mul_sum]
    congr 1
    apply sum_congr rfl;intro i _
    ring

theorem angular_singlet_blind_to_orientations {K:ℕ}(h:ℝ)(P R:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (radii:∀i,‖P i‖=‖R i‖){r:ℝ}(rp:0<r):
    (∫ω:FiveSphere,multiWarp h P Q (r • ω.val) ∂sphereMeasure)=
      ∫ω:FiveSphere,multiWarp h R Q (r • ω.val) ∂sphereMeasure:=by
  rw [(actual_multicentre_shell_mean h P Q rp).2,(actual_multicentre_shell_mean h R Q rp).2]
  simp_rw [radii]

#print axioms actual_unit_shell
#print axioms actual_shell_green
#print axioms actual_multicentre_shell_mean
#print axioms angular_singlet_blind_to_orientations
end AdS5CFT4.Moduli.Multi.Shell

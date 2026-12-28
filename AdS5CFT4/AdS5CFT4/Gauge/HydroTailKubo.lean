import AdS5CFT4.Gauge.HydroTailQuartic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Actual classical KMS modewise real-frequency transform of the
nonoscillating shear/shear and sound/sound modes. The DC subtraction
is imposed before the momentum integral, yielding an absolute L¹
quantity. The universal square-root coefficient is independently
derived, and the unsubtracted UV contribution is explicitly cutoff
dependent. No microscopic UV viscosity prediction. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Set Filter
open scoped Topology
theorem true_mode_laplace {rate:ℝ}(hrate:0<rate)(ω:ℝ):
    (∫t in Ioi (0:ℝ),exp (-rate*t)*cos (ω*t))=rate/(rate^2+ω^2):=by
  let z:ℂ:=-(rate:ℂ)+Complex.I*(ω:ℂ)
  have hz:z.re<0:=by simpa [z,Complex.mul_re] using neg_neg_of_pos hrate
  have I:=integrableOn_exp_mul_complex_Ioi hz 0
  have E:(fun t:ℝ=>exp (-rate*t)*cos (ω*t))=fun t:ℝ=>(Complex.exp (z*(t:ℂ))).re:=by
    funext t;norm_num [z,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;>ring
  have R:(∫t in Ioi (0:ℝ),(Complex.exp (z*(t:ℂ))).re)=(∫t in Ioi (0:ℝ),Complex.exp (z*(t:ℂ))).re:=by
    simpa only [RCLike.re_to_complex] using integral_re I
  rw [E,R,integral_exp_mul_complex_Ioi hz 0]
  norm_num [z,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;>ring
def diffusiveExcess(a ω p:ℝ):ℝ:=
   p^2*(a*p^2/((a*p^2)^2+ω^2)-1/(a*p^2))
theorem actual_time_subtraction {a p:ℝ}(ha:0<a)(hp:0<p)(ω:ℝ):
    diffusiveExcess a ω p=p^2*
      ((∫t in Ioi (0:ℝ),exp (-(a*p^2)*t)*cos (ω*t))-
       (∫t in Ioi (0:ℝ),exp (-(a*p^2)*t)*cos ((0:ℝ)*t))) :=by
  rw [true_mode_laplace (by positivity),true_mode_laplace (by positivity)]
  unfold diffusiveExcess
  field_simp [ha.ne',hp.ne',show (a*p^2)^2+ω^2≠0 by positivity];ring
theorem actual_scaled_sub {a ω p:ℝ}(ha:0<a)(hw:0<ω)(hp:0<p):
    diffusiveExcess a ω p= -(1/a)*quarticKernel (sqrt (a/ω)*p):=by
  have E:(sqrt (a/ω)*p)^4=(a/ω)^2*p^4:=by
    rw [mul_pow,show (sqrt (a/ω))^4=((sqrt (a/ω))^2)^2 by ring,sq_sqrt (by positivity)]
  unfold diffusiveExcess quarticKernel
  rw [E]
  have J:0<(a*p^2)^2+ω^2:=by positivity
  have K:0<1+(a/ω)^2*p^4:=by positivity
  field_simp [ha.ne',hw.ne',hp.ne',J.ne',K.ne'] <;>ring
def subtracted(a ω:ℝ):ℝ:=∫p in Ioi (0:ℝ),diffusiveExcess a ω p
theorem actual_subtracted {a ω:ℝ}(ha:0<a)(hw:0<ω):
    IntegrableOn (diffusiveExcess a ω) (Ioi 0)∧
    subtracted a ω= -(π/(2*root2))*sqrt ω/(a*sqrt a):=by
  have B:0<sqrt (a/ω):=by positivity
  have I:IntegrableOn (fun p=>quarticKernel (sqrt (a/ω)*p)) (Ioi 0):=by
    have A:IntegrableOn (fun p=>quarticKernel (sqrt (a/ω)*p)) (Ioi (0/sqrt (a/ω))) :=
      (integrableOn_Ioi_comp_mul_left_iff quarticKernel (0/sqrt (a/ω)) B).mpr (by simpa using actual_quartic_mass.1)
    simpa using A
  constructor
  · apply (I.const_mul (-(1/a))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact (actual_scaled_sub ha hw hp).symm
  · unfold subtracted
    rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp=>actual_scaled_sub ha hw hp),
       integral_const_mul,integral_comp_mul_left_Ioi quarticKernel 0 B]
    simp only [smul_eq_mul,mul_zero]
    rw [actual_quartic_mass.2]
    rw [sqrt_div ha.le]
    field_simp [ha.ne',hw.ne',sqrt_ne_zero'.mpr ha,sqrt_ne_zero'.mpr hw,root2_pos.ne'] <;>ring
theorem scaling_attenuation {a b ω:ℝ}(ha:0<a)(hb:0<b)(hw:0<ω):
    subtracted (a/b) ω=b*sqrt b*subtracted a ω:=by
  rw [(actual_subtracted (div_pos ha hb) hw).2,(actual_subtracted ha hw).2,sqrt_div ha.le]
  field_simp [ha.ne',hb.ne',sqrt_ne_zero'.mpr ha,sqrt_ne_zero'.mpr hb,root2_pos.ne'] <;>ring

def soundRatio:ℝ:=(3/2)*sqrt (3/2)
def transportExcess(T D ω:ℝ):ℝ:=T/(2*π^2)*
   ((7/15:ℝ)*subtracted (2*D) ω+(1/15:ℝ)*subtracted (4*D/3) ω)
/-- Exact nonanalytic leading modewise subtracted response for the
conformal damping ratio D_s=2D/3. The full Gaussian model also has
oscillatory terms with separately controlled time tail. -/
theorem actual_nonanalytic {D ω:ℝ}(hD:0<D)(hw:0<ω)(T:ℝ):
    transportExcess T D ω= -T*(7+soundRatio)*sqrt ω/(240*π*D*sqrt D):=by
  unfold transportExcess soundRatio
  rw [show 4*D/3=(2*D)/(3/2:ℝ) by ring,
      scaling_attenuation (by positivity :0<2*D) (by norm_num:0<(3/2:ℝ)) hw,
      (actual_subtracted (by positivity :0<2*D) hw).2,
      sqrt_mul (by norm_num:0≤(2:ℝ))]
  change _=_
  have Q:root2^2=2:=root2_sq
  change T/(2*π^2)*((7/15:ℝ)*(-(π/(2*root2))*sqrt ω/(2*D*(root2*sqrt D)))+
        (1/15:ℝ)*((3/2)*sqrt (3/2)*(-(π/(2*root2))*sqrt ω/(2*D*(root2*sqrt D)))))=_
  calc _= -T*(7+(3/2)*sqrt (3/2))*sqrt ω/(120*π*D*sqrt D*root2^2):=by
         field_simp [pi_ne_zero,hD.ne',sqrt_ne_zero'.mpr hD,root2_pos.ne'] <;>ring
       _=_:=by rw [Q];ring
/-- Cutoff DC contribution from the same nonoscillating mode pairs.
The separate independent oscillating terms may add analytic cutoff
terms; this is not a renormalized microscopic viscosity. -/
def staticMode(a Λ:ℝ):ℝ:=∫p in Ioo (0:ℝ) Λ,p^2*(1/(a*p^2))
theorem static_mode {a Λ:ℝ}(ha:0<a)(hΛ:0<Λ):staticMode a Λ=Λ/a:=by
  unfold staticMode
  have E:(∫p in Ioo (0:ℝ) Λ,p^2*(1/(a*p^2)))=(∫p in Ioo (0:ℝ) Λ,1/a):=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    change p^2*(1/(a*p^2))=1/a
    field_simp [ha.ne',hp.1.ne']
  rw [E,integral_const]
  simp [volume_real_Ioo_of_le hΛ.le];ring
def staticEFT(T D Λ:ℝ):ℝ:=T/(2*π^2)*
   ((7/15:ℝ)*staticMode (2*D) Λ+(1/15:ℝ)*staticMode (4*D/3) Λ)
theorem actual_static_cutoff {D Λ:ℝ}(hD:0<D)(hΛ:0<Λ)(T:ℝ):
    staticEFT T D Λ=17*T*Λ/(120*π^2*D):=by
  unfold staticEFT
  rw [static_mode (by positivity) hΛ,static_mode (by positivity) hΛ]
  field_simp [pi_ne_zero,hD.ne'] <;>ring
#print axioms true_mode_laplace
#print axioms actual_subtracted
#print axioms actual_nonanalytic
#print axioms actual_static_cutoff
end AdS5CFT4.Gauge.HydroTail

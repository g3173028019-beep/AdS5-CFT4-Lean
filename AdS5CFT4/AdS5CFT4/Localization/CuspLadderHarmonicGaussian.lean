import AdS5CFT4.Localization.CuspLadderHarmonicBounds
import AdS5CFT4.Localization.CuspLadderGlobalForm
/-! A genuinely normalized Gaussian gives the exact harmonic
oscillator upper bound on the actual interacting scalar-ladder
Rayleigh infimum. The second moment is measured by an improper
whole-line derivative, rather than assumed Gaussian folklore. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderHarmonic
open Perturbative.CuspLadder

def gaussPrimitive(x:ℝ):ℝ:=x*gaussDensity x
def gaussD(x:ℝ):ℝ:=gaussDensity x-2*(x^2*gaussDensity x)

lemma gaussD_jet(x:ℝ):HasDerivAt gaussPrimitive (gaussD x) x:=by
  unfold gaussPrimitive gaussD gaussDensity
  have H:= (hasDerivAt_id x).mul (((hasDerivAt_id x).pow 2).neg.exp)
  convert H using 1
  · funext t;rfl
  · simp only [id_eq,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
    ring
lemma gaussPrimitive_L1:Integrable gaussPrimitive:=by
  apply (gaussDensity_L1.add gaussMoment_L1).mono'
  · have C:Continuous gaussDensity:=by unfold gaussDensity;fun_prop
    exact (continuous_id.mul C).aestronglyMeasurable
  · apply ae_of_all
    intro x
    unfold gaussPrimitive
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<gaussDensity x by unfold gaussDensity;positivity)]
    change |x| * gaussDensity x≤gaussDensity x+x^2*gaussDensity x
    have H:|x|≤1+x^2:=by nlinarith [sq_abs x,sq_nonneg (|x|-1/2)]
    nlinarith [mul_le_mul_of_nonneg_right H (show 0≤gaussDensity x by unfold gaussDensity;positivity)]
lemma gaussD_L1:Integrable gaussD:=gaussDensity_L1.sub (gaussMoment_L1.const_mul 2)

lemma gaussD_mass:(∫x,gaussD x)=0:=by
  have T:Tendsto gaussPrimitive atTop (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0) (fun x _=>gaussD_jet x) gaussD_L1.integrableOn gaussPrimitive_L1.integrableOn
  have B:Tendsto gaussPrimitive atBot (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=0) (fun x _=>gaussD_jet x) gaussD_L1.integrableOn gaussPrimitive_L1.integrableOn
  have H:(∫x in Iic 0,gaussD x)=gaussPrimitive 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>gaussD_jet x) gaussD_L1.integrableOn B,sub_zero]
  have J:(∫x in Ioi 0,gaussD x)= -gaussPrimitive 0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>gaussD_jet x) gaussD_L1.integrableOn T,zero_sub]
  rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    gaussD_L1.integrableOn gaussD_L1.integrableOn,H,J,add_neg_cancel]

theorem true_gauss_moment:gaussMoment=Real.sqrt π/2:=by
  have H:=gaussD_mass
  unfold gaussD at H
  rw [integral_sub gaussDensity_L1 (gaussMoment_L1.const_mul 2),integral_const_mul,gaussDensity_mass] at H
  change Real.sqrt π-2*gaussMoment=0 at H
  linarith

lemma gaussian_kin_exact{a:ℝ}(A:0<a):kinetic (gaussianTrial A)=a^2/2:=by
  rw [gaussian_kinetic A,true_gauss_moment]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'] <;>ring

lemma dip_gaussian_read{φ:ℝ}(P:-1<Real.cos φ){a:ℝ}(A:0<a):
    peak φ-potential φ (gaussianTrial A)≤curv φ/(2*a^2):=by
  have M:0<Real.sqrt π:=Real.sqrt_pos.mpr Real.pi_pos
  rw [gaussian_potential A,localPotential]
  let r:=a⁻¹
  have J:Integrable (fun x:ℝ=>shape φ (r*x)*gaussDensity x):=by
    apply (gaussDensity_L1.const_mul (peak φ)).mono'
    · exact (((shape_cont P).comp (continuous_const.mul continuous_id)).mul (by unfold gaussDensity;fun_prop)).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (mul_nonneg (shape_bound P _).1 (by unfold gaussDensity;positivity))]
      exact mul_le_mul_of_nonneg_right (shape_bound P _).2 (by unfold gaussDensity;positivity)
  have E:Integrable (fun x:ℝ=>dip φ (r*x)*gaussDensity x):=by
    unfold dip
    convert (gaussDensity_L1.const_mul (peak φ)).sub J using 1
    funext x;simp only [Pi.sub_apply];ring
  have U:Integrable (fun x:ℝ=>curv φ*r^2*(x^2*gaussDensity x)):=gaussMoment_L1.const_mul _
  have H:(∫x:ℝ,dip φ (r*x)*gaussDensity x)≤∫x:ℝ,curv φ*r^2*(x^2*gaussDensity x):=by
    apply integral_mono E U
    intro x
    have B:=mul_le_mul_of_nonneg_right (dip_quadratic_upper P (r*x)) (show 0≤gaussDensity x by unfold gaussDensity;positivity)
    exact B.trans_eq (by ring)
  unfold dip at H
  have V:(∫x:ℝ,(peak φ-shape φ (r*x))*gaussDensity x)=peak φ*Real.sqrt π-∫x:ℝ,shape φ (r*x)*gaussDensity x:=by
    simp_rw [sub_mul]
    rw [integral_sub (gaussDensity_L1.const_mul (peak φ)) J,integral_const_mul,gaussDensity_mass]
  rw [V,integral_const_mul,show (∫x:ℝ,x^2*gaussDensity x)=gaussMoment from rfl,true_gauss_moment] at H
  change peak φ-(∫x:ℝ,shape φ (r*x)*gaussDensity x)/Real.sqrt π≤curv φ/(2*a^2)
  have W:(peak φ-(∫x:ℝ,shape φ (r*x)*gaussDensity x)/Real.sqrt π)*Real.sqrt π=
      peak φ*Real.sqrt π-∫x:ℝ,shape φ (r*x)*gaussDensity x:=by field_simp [M.ne']
  have Y:(curv φ/(2*a^2))*Real.sqrt π=curv φ*r^2*(Real.sqrt π/2):=by unfold r;field_simp [A.ne'] <;>ring
  have H1:(peak φ-(∫x:ℝ,shape φ (r*x)*gaussDensity x)/Real.sqrt π)*Real.sqrt π≤(curv φ/(2*a^2))*Real.sqrt π:=by rw [W,Y];exact H
  by_contra! K
  exact (not_lt_of_ge H1) (mul_lt_mul_of_pos_right K M)

theorem actual_harmonic_upper{κ φ:ℝ}(K:0<κ)(P:-1<Real.cos φ):
    groundEnergy κ φ+κ*peak φ≤Real.sqrt κ*Real.sqrt (curv φ):=by
  let d:=Real.sqrt κ*Real.sqrt (curv φ)
  let a:=Real.sqrt d
  have D:0<d:=mul_pos (Real.sqrt_pos.mpr K) (Real.sqrt_pos.mpr (curv_pos P))
  have A:0<a:=Real.sqrt_pos.mpr D
  have A2:a^2=d:=Real.sq_sqrt D.le
  have D2:d^2=κ*curv φ:=by unfold d;rw [mul_pow,Real.sq_sqrt K.le,Real.sq_sqrt (curv_pos P).le]
  have H:=ground_upper K.le P (gaussianTrial A)
  unfold rayleigh at H
  rw [gaussian_kin_exact A] at H
  have W:=mul_le_mul_of_nonneg_left (dip_gaussian_read P A) K.le
  have E:κ*(curv φ/(2*a^2))=d/2:=by rw [A2];field_simp [D.ne'];nlinarith only [D2]
  rw [E] at W
  rw [A2] at H
  linarith

#print axioms true_gauss_moment
#print axioms actual_harmonic_upper
end AdS5CFT4.Localization.LadderHarmonic

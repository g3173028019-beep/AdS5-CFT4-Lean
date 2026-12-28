import AdS5CFT4.SUSY.CrossingSlope

/-! # Differentiate actual 2222 crossing in a common convergence lens
Both channel sums and their complex derivatives come from the same positive
spectral datum at s>1/2. The differentiated inhomogeneous source is the
short-sector crossing defect, not zero. No assumption on the sign of light
scalar contributions is introduced. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossSlope
open AdS5CFT4.SUSY.Long2222 AdS5CFT4.SUSY.PositiveBlock AdS5CFT4.SUSY.PositiveOPE
open AdS5CFT4.SUSY.StressBootstrap AdS5CFT4.SUSY.StressCross
open Filter Finset Set
open scoped Topology ENNReal

def lens (s:ℝ) := {z:ℂ | z∈disk s ∧ 1-z∈disk s}
def wave (D:LongDatum) (z:ℂ) := (1-z)^4*regularAtomic D.dimension D.spin z z-
  z^4*regularAtomic D.dimension D.spin (1-z) (1-z)
def weighted (D:LongDatum) (z:ℂ) := (weight D:ℂ)*wave D z
def shortSource (short:Four) (z:ℂ) := -defect short z z 0 0

theorem lens_open (s:ℝ) : IsOpen (lens s) := (disk_open s).inter ((disk_open s).preimage (continuous_const.sub continuous_id))
theorem center_mem {s:ℝ} (sH:1/2<s) : ((1/2:ℝ):ℂ)∈lens s := by
  have h : ((1/2:ℝ):ℂ)∈disk s := ⟨by simpa [Complex.norm_real] using sH,Complex.ofReal_mem_slitPlane.mpr (by norm_num)⟩
  exact ⟨h,by rwa [show 1-((1/2:ℝ):ℂ)=((1/2:ℝ):ℂ) by norm_num]⟩

theorem wave_kernel (D:LongDatum) (z:ℂ) : wave D z=kernel D z z := by unfold wave kernel u v;ring

theorem wave_real (D:LongDatum) (r:ℝ) : (wave D r).re=crossing D.dimension D.spin r := by
  unfold wave crossing diagonal
  have e: (1:ℂ)-(r:ℂ)=((1-r:ℝ):ℂ) := by push_cast;rfl
  rw [e,←Complex.ofReal_pow,←Complex.ofReal_pow,Complex.sub_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem wave_analytic (D:LongDatum) {s:ℝ} (s1:s<1) {z:ℂ} (Z:z∈lens s) : AnalyticAt ℂ (wave D) z := by
  have A {t:ℂ} (T:t∈disk s) := diagonal_analytic D.long_bound (show AdS5CFT4.SUSY.Blocks.InPatch t from
    ⟨ENNReal.coe_lt_coe.mpr (show ‖t‖₊<1 from T.1.trans s1),T.2⟩)
  have m:AnalyticAt ℂ (fun w:ℂ↦1-w) z := analyticAt_const.sub analyticAt_id
  exact ((m.pow 4).mul (A Z.1)).sub ((analyticAt_id.pow 4).mul ((A Z.2).comp m))

theorem wave_bound (D:LongDatum) {s:ℝ} (s0:0<s) (s1:s<1) {z:ℂ} (Z:z∈lens s) :
    ‖weighted D z‖≤2*contribution D s := by
  have H: ‖1-z‖≤1:=Z.2.1.le.trans s1.le;have J:‖z‖≤1:=Z.1.1.le.trans s1.le
  have N:0≤contribution D s := contribution_nonneg _ s0 s1
  have e:weighted D z=(1-z)^4*term D z z-z^4*term D (1-z) (1-z) := by unfold weighted wave term;ring
  rw [e]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  have a:=mul_le_mul (pow_le_one₀ (norm_nonneg _) H (n:=4)) (term_envelope D s0 s1 Z.1 Z.1) (norm_nonneg _) zero_le_one
  have b:=mul_le_mul (pow_le_one₀ (norm_nonneg _) J (n:=4)) (term_envelope D s0 s1 Z.2 Z.2) (norm_nonneg _) zero_le_one
  linarith

theorem weight_slope (D:LongDatum) {s:ℝ} (sH:1/2<s) (s1:s<1) :
    (deriv (weighted D) ((1/2:ℝ):ℂ)).re=weight D*deriv (crossing D.dimension D.spin) (1/2) := by
  have H:=(wave_analytic D s1 (center_mem sH)).differentiableAt.hasDerivAt
  have e : (fun r:ℝ ↦ (wave D (r:ℂ)).re)=crossing D.dimension D.spin := funext (wave_real D)
  have hr := H.real_of_complex
  rw [e] at hr
  have w : deriv (weighted D) ((1/2:ℝ):ℂ)=(weight D:ℂ)*deriv (wave D) ((1/2:ℝ):ℂ) := (H.const_mul _).deriv
  rw [w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←hr.deriv]

theorem differentiated_source {ι:Type*} (d:ι→LongDatum) (short:Four) {s:ℝ}
    (sH:1/2<s) (s1:s<1) (S:Summable (fun i ↦ contribution (d i) s))
    (cross:∀z∈lens s,defect (dressed short (StressBootstrap.series d)) z z 0 0=0) :
    HasSum (fun i ↦ weight (d i)*deriv (crossing (d i).dimension (d i).spin) (1/2))
      (deriv (shortSource short) ((1/2:ℝ):ℂ)).re := by
  have s0:0<s:=by linarith
  have Z:=center_mem sH
  have F (i:ι) : DifferentiableOn ℂ (weighted (d i)) (lens s) := fun z hz ↦
    ((wave_analytic (d i) s1 hz).differentiableAt.const_mul _).differentiableWithinAt
  have T:=Complex.hasSum_deriv_of_summable_norm (S.mul_left (2:ℝ)) F (lens_open s) (fun i _ hz ↦ wave_bound (d i) s0 s1 hz) Z
  have Q: (fun z:ℂ ↦ ∑' i,weighted (d i) z)=ᶠ[𝓝 ((1/2:ℝ):ℂ)] shortSource short := by
    filter_upwards [(lens_open s).mem_nhds Z] with z hz
    have nz:=Complex.slitPlane_ne_zero hz.2.2
    have P:=physical_sum d short (show v z z≠0 from mul_ne_zero nz nz)
      (absolute d s0 s1 S hz.1 hz.1).of_norm (absolute d s0 s1 S hz.2 hz.2).of_norm (cross z hz)
    simpa only [shortSource,weighted,wave_kernel] using P.tsum_eq
  rw [Q.deriv_eq] at T
  simpa only [Complex.reCLM_apply,weight_slope _ sH s1] using Complex.reCLM.hasSum T

#print axioms differentiated_source
end AdS5CFT4.SUSY.CrossSlope

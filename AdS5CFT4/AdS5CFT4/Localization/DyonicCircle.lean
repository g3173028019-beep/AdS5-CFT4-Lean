import AdS5CFT4.Localization.MagneticCircle
import AdS5CFT4.Localization.LineGlobalForm
import AdS5CFT4.Localization.WilsonDisk
import AdS5CFT4.Moduli.ChargeCovariance
/-! # S-dual line test and the independently normalized (p,q)-string disk
The rank-two equality compares distinct measured insertions on the full
upper half-plane (with axion). At general (p,q) we identify the electric
Legendre saddle of the classical D1 with the cutoff string disk only;
no uncomputed finite-rank dyonic line is postulated to have that value. -/
open Real MeasureTheory Filter Matrix UpperHalfPlane
open scoped Topology UpperHalfPlane MatrixGroups
noncomputable section
namespace AdS5CFT4.Localization.DyonicCircle
open MagneticCircle Moduli WilsonDisk

def electric (τ : ℍ) := circleSU 2 (8*(π/τ.im))
theorem S_parameter (τ : ℍ) : π/(ModularGroup.S • τ).im=u τ.re τ.im := by
  rw [UpperHalfPlane.modular_S_smul]
  simp only [UpperHalfPlane.mk_im,Complex.inv_im,Complex.neg_im,neg_neg,Complex.normSq_neg,UpperHalfPlane.coe_im,Complex.normSq_apply,Complex.neg_re,UpperHalfPlane.coe_re]
  unfold u;field_simp [τ.im_pos.ne',(by nlinarith [sq_nonneg τ.re,τ.im_pos] : τ.re*τ.re+τ.im*τ.im≠0)] <;>ring

theorem actual_S (τ : ℍ) : magnetic τ.re τ.im=electric (ModularGroup.S • τ) := by
  rw [exact τ.im_pos,electric,su2_electric (by positivity : 0≤π/(ModularGroup.S • τ).im),S_parameter]

theorem genuine_test (τ : ℍ) :
    LineGlobalForm.allowed .su 1 0 ∧ LineGlobalForm.allowed .plus 0 1 ∧
    ¬LineGlobalForm.allowed .su 0 1 ∧ magnetic τ.re τ.im=electric (ModularGroup.S • τ) :=
  ⟨LineGlobalForm.genuine.1,LineGlobalForm.genuine.2.2.1,LineGlobalForm.genuine.2.1,actual_S τ⟩

/-- Planar effective source (not an assumption about the finite-N path
integral); the sign is that of the DBI+axion Wess–Zumino coupling. -/
def effective (N : ℕ) (p q : ℤ) (τ : ℍ) := 4*π*(N:ℝ)*einsteinTensionSq p q τ

theorem invariant (N : ℕ) (p q : ℤ) (M : SL(2,ℤ)) (τ : ℍ) :
    effective N (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ)=effective N p q τ := by
  unfold effective;rw [einstein_tension_SL2Z]

def disk (N : ℕ) (τ : ℍ) (H R ε : ℝ) :=
  exp (-(sqrt (4*π*N/τ.im)/(2*π))*H*renArea R ε)

theorem dbi_disk (N : ℕ) (p q : ℤ) (hq : q≠0) (τ : ℍ) {R : ℝ} (hR : 0<R) :
    ∃ H : ℝ, IsGreatest ((fluxHamiltonian p q τ.re τ.im) '' Set.Ioo (-1:ℝ) 1) H ∧
      Tendsto (disk N τ H R) (𝓝[>] (0:ℝ)) (𝓝 (exp (sqrt (effective N p q τ)))) := by
  let H := sqrt (τ.im*einsteinTensionSq p q τ)
  refine ⟨H,fixed_flux_to_duality_factor p q hq τ,?_⟩
  have A : 0≤4*π*(N:ℝ)/τ.im := by positivity
  have Z : sqrt (4*π*N/τ.im)*H=sqrt (effective N p q τ) := by
    unfold H;rw [←sqrt_mul A];unfold effective;congr 1;field_simp [τ.im_pos.ne']
  have L := ((renArea_limit hR).const_mul (-(sqrt (4*π*N/τ.im)/(2*π))*H)).rexp
  have C : (-(sqrt (4*π*N/τ.im)/(2*π))*H)*(-2*π)=sqrt (effective N p q τ) := by rw [←Z];field_simp [pi_ne_zero] <;>ring
  change Tendsto (fun ε ↦disk N τ H R ε) _ _
  simpa only [disk,C] using L

#print axioms genuine_test
#print axioms dbi_disk
end AdS5CFT4.Localization.DyonicCircle

import AdS5CFT4.Localization.InstantonSchwinger
import AdS5CFT4.Localization.InstantonGaussianTail
import AdS5CFT4.Localization.InstantonDictionary
import AdS5CFT4.Localization.InstantonMass
/-! # Exact SU(2) first Fourier mode at all positive gauge couplings
From the original massive one-box partition integral, the true
two-dimensional coupling Laplacian gives the complementary-error-function
amplitude. This does not truncate the full theory to k=±1. -/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonExact
open InstantonMode InstantonGaussianTail InstantonSchwinger

def Q (y : ℝ) := exp (4*y)*tail (2*sqrt y)
def S (y : ℝ) := y*sqrt y
def closed (y : ℝ) := -4+8*y-32*S y*Q y
def closed1 (y : ℝ) := 8+32*y-(48*sqrt y+128*S y)*Q y
def closed2 (y : ℝ) := 32-(24/sqrt y+192*sqrt y)*Q y-(48*sqrt y+128*S y)*(4*Q y-1/sqrt y)

theorem mass_closed {y : ℝ} (hy : 0<y) : H y=closed y := by
  have p := sqrt_pos.2 hy
  have q : 0<2*sqrt y := by positivity
  have sq : (2*sqrt y)^2=4*y := by rw [mul_pow,sq_sqrt hy.le];ring
  have C' (u : ℝ) : phi y u=C (2*sqrt y) u := by rw [phi,C,sq]
  rw [schwinger hy];simp_rw [C'];rw [chart q];unfold closed S Q G;rw [sq]
  rw [show (2*sqrt y)^3=8*y*sqrt y by rw [pow_succ,sq];ring,Real.exp_neg]
  field_simp [p.ne',(exp_pos _).ne'] <;>ring

theorem actual_mass {y : ℝ} (hy : 0<y) : deriv (deriv (InstantonMass.chiral (1/(2*sqrt y)))) 0=H y := by
  rw [InstantonMass.normalized_mass,←hessian_average hy];congr 1;funext x;congr 1;unfold InstantonMass.gapₐ;ring

private theorem dQ {y : ℝ} (hy : 0<y) : HasDerivAt Q (4*Q y-1/sqrt y) y := by
  have r := Real.hasDerivAt_sqrt hy.ne';have q := (dtail (2*sqrt y)).comp y (r.const_mul 2)
  apply (((((hasDerivAt_id' y).const_mul (4:ℝ)).exp).fun_mul q)).congr_deriv
  unfold G Q;rw [show (2*sqrt y)^2=4*y by rw [mul_pow,sq_sqrt hy.le];ring,Real.exp_neg];simp only [Function.comp_apply]
  field_simp [(sqrt_pos.2 hy).ne',(exp_pos _).ne'] <;> ring
private theorem dS {y : ℝ} (hy : 0<y) : HasDerivAt S (3/2*sqrt y) y := by
  apply ((hasDerivAt_id' y).fun_mul (Real.hasDerivAt_sqrt hy.ne')).congr_deriv
  field_simp [(sqrt_pos.2 hy).ne'];nlinarith [sq_sqrt hy.le]
private theorem dC {y : ℝ} (hy : 0<y) : HasDerivAt closed (closed1 y) y := by
  apply ((((hasDerivAt_id' y).const_mul (8:ℝ)).const_add (-4)).sub (((dS hy).const_mul 32).fun_mul (dQ hy))).congr_deriv
  unfold closed1 S;field_simp [(sqrt_pos.2 hy).ne'];ring
private theorem dC1 {y : ℝ} (hy : 0<y) : HasDerivAt closed1 (closed2 y) y := by
  apply ((((hasDerivAt_id' y).const_mul (32:ℝ)).const_add 8).sub ((((Real.hasDerivAt_sqrt hy.ne').const_mul 48).fun_add ((dS hy).const_mul 128)).fun_mul (dQ hy))).congr_deriv
  unfold closed2;ring

theorem amplitude {y : ℝ} (hy : 0<y) : A y=12*y^2-3*sqrt π*exp (4*y)*S y*(1+8*y)*erfc (2*sqrt y) := by
  have H1C {v : ℝ} (hv : 0<v) : H1 v=closed1 v := by
    have E : H=ᶠ[𝓝 v] closed := (lt_mem_nhds hv).mono (fun t ht ↦mass_closed ht)
    rw [←(H_d hv).deriv,E.deriv_eq,(dC hv).deriv]
  have E : H1=ᶠ[𝓝 y] closed1 := (lt_mem_nhds hy).mono (fun t ht ↦H1C ht)
  have V : H2 y=closed2 y := by rw [←(H1_d hy).deriv,E.deriv_eq,(dC1 hy).deriv]
  unfold A;rw [V,H1C hy];unfold closed2 closed1 S Q erfc
  field_simp [(sqrt_pos.2 hy).ne',(sqrt_pos.2 Real.pi_pos).ne']; ring_nf;rw [sq_sqrt hy.le] <;>ring

def original (y θ : ℝ) := exp (-2*y)*cos θ*(deriv (deriv (InstantonMass.chiral (1/(2*sqrt y)))) 0)
/-- End to end: both mass and coupling derivatives of the original
normalized chiral coefficient. Add its conjugate for the real pair. -/
theorem original_mode {y : ℝ} (hy : 0<y) (θ : ℝ) :
    y^2/4*(deriv (deriv (fun t ↦original t θ)) y+4*deriv (deriv (original y)) θ)=
    exp (-2*y)*cos θ*(12*y^2-3*sqrt π*exp (4*y)*S y*(1+8*y)*erfc (2*sqrt y)) := by
  have E : (fun t ↦original t θ)=ᶠ[𝓝 y] fun t ↦wave t θ := (lt_mem_nhds hy).mono (fun t ht ↦by change original t θ=wave t θ;unfold original wave;rw [actual_mass ht])
  have F : original y=wave y := by funext t;rw [original,wave,actual_mass hy]
  rw [E.deriv.deriv_eq,F,fourier_laplacian hy,amplitude hy]
#print axioms original_mode
end AdS5CFT4.Localization.InstantonExact

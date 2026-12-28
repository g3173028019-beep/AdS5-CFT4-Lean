import AdS5CFT4.Protected.IIBThreeFormMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # Spin-one Regge diffusion on the actual forward log radius
Brower Dijuric Tan arXiv:0812.0354, (3.14)--(3.19),(4.27)--(4.29):
the leading planar antisymmetric tensor Reggeization at j≈1 is a
physical input. Its forward equation uses z∂z(z∂z), not the spin-two
curvature shift. The signed mass is read from the already independently
proved linearized ten-dimensional IIB three-form equation.
Physical ν of that source is half the Fourier wavenumber used here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Odderon
open Real Complex Filter
open scoped Topology
open AdS5CFT4.Protected.KK.ThreeForm

def intercept (T m:ℝ):ℝ:=1-m^2/(2*T)
def spin (T m q:ℝ):ℝ:=1-(q^2+m^2)/(2*T)
def radial (f:ℝ→ℂ) (z:ℝ):ℂ:=(z:ℂ)*deriv (fun w:ℝ=>(w:ℂ)*deriv f w) z
def logWave (q z:ℝ):ℂ:=Complex.exp ((q:ℂ)*Complex.I*(Real.log z:ℝ))
def flatWave (q u:ℝ):ℂ:=Complex.exp ((q:ℂ)*Complex.I*(u:ℂ))
def reggeRadial (T m:ℝ) (f:ℝ→ℂ) (z:ℝ):ℂ:=
    f z+(radial f z-(m:ℂ)^2*f z)/(2*(T:ℂ))

theorem logWave_deriv (q:ℝ) {z:ℝ} (Z:0<z):
    HasDerivAt (logWave q) ((q:ℂ)*Complex.I*logWave q z/(z:ℂ)) z:=by
  have D:=((Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt z (Real.hasDerivAt_log Z.ne'))
  have E:HasDerivAt (fun w:ℝ=>(Real.log w:ℂ)) ((z:ℂ)⁻¹) z:=by
    simpa [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_inv] using D
  unfold logWave
  convert ((E.const_mul ((q:ℂ)*Complex.I)).cexp) using 1 <;>ring

theorem actual_radial_wave (q:ℝ) {z:ℝ} (Z:0<z):
    radial (logWave q) z=-(q:ℂ)^2*logWave q z:=by
  have E:(fun w:ℝ=>(w:ℂ)*deriv (logWave q) w)=ᶠ[nhds z]
      (fun w=>(q:ℂ)*Complex.I*logWave q w):=by
    filter_upwards [lt_mem_nhds Z] with w W
    rw [(logWave_deriv q W).deriv]
    field_simp [Complex.ofReal_ne_zero.mpr W.ne'] <;>ring
  unfold radial
  rw [E.deriv_eq,((logWave_deriv q Z).const_mul ((q:ℂ)*Complex.I)).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr Z.ne']
  ring_nf
  rw [Complex.I_sq]
  ring

theorem radial_spin (T m q:ℝ) (TT:T≠0) {z:ℝ} (Z:0<z):
    reggeRadial T m (logWave q) z=(spin T m q:ℂ)*logWave q z:=by
  unfold reggeRadial spin
  rw [actual_radial_wave q Z]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr TT] <;>ring

theorem exact_edge {T:ℝ} (TT:0<T) (m q:ℝ):
    spin T m q ≤ intercept T m∧(spin T m q=intercept T m↔q=0):=by
  unfold spin intercept
  constructor
  · apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · constructor
    · intro H
      field_simp [TT.ne'] at H
      nlinarith
    · intro h;subst q;ring

theorem selected_IIB_mass_edge {L T:ℝ} (hL:0<L) (hT:0<T) (B:Field)
    (m:ℝ)(x:Chart)(I:Slot)(hI:I.card=2)(hB:smoothAt B x)(hn:B x I≠0)
    (mode:massOp L B=cscale (m:ℂ) B)
    (poly:massOp L (massOp L B) x I-(4/L:ℝ)*massOp L B x I-
      (eigenvalue 0 L:ℂ)*B x I=0):
    (m*L=4 ∧ intercept T (m*L)=1-8/T)∨
    (m*L=0 ∧ intercept T (m*L)=1):=by
  rcases eigen_roots hL 0 B m x I hI hB hn mode poly with H|H
  · right
    have H0:m*L=0:=by simpa only [Nat.cast_zero,neg_zero] using H
    rw [H0];norm_num [intercept]
  · left
    have H4:m*L=4:=by simpa only [Nat.cast_zero,zero_add] using H
    rw [H4];constructor
    · rfl
    · unfold intercept;ring

end AdS5CFT4.Perturbative.Odderon
#print axioms AdS5CFT4.Perturbative.Odderon.actual_radial_wave
#print axioms AdS5CFT4.Perturbative.Odderon.selected_IIB_mass_edge

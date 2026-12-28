import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The noncompact scalar two-site sector: genuine light-ray harmonic kernel

Physical input distinct from the compact SU(2) truncation: the planar
one-loop null-line two-scalar exchange kernel for collinear conformal
spin j=1/2, in units λ/(8π²). Its action is an integral over two *actual*
affine shifts along the line, with the subtraction at the singular endpoint.
For the translation-invariant degree-S lowest weight, compute the integral
and both periodic bonds, including the even-spin trace projection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Real Set Filter Finset
open scoped Topology

def lineKernel (f : ℝ→ℝ→ℝ) (x y : ℝ) := ∫ a in 0..1,
  (2*f x y-f ((1-a)*x+a*y) y-f x ((1-a)*y+a*x))/a
def primary (S : ℕ) (x y : ℝ) := (x-y)^S
def periodicKernel (f : ℝ→ℝ→ℝ) (x y : ℝ) := lineKernel f x y+lineKernel (fun v w=>f w v) y x
def cyclicPrimary (S : ℕ) (x y : ℝ) := (primary S x y+primary S y x)/2

theorem homogeneous_raising (S : ℕ) (x y z : ℝ) : primary S (x+z) (y+z)=primary S x y := by simp [primary]
theorem swap_primary (S : ℕ) (x y : ℝ) : primary S y x=(-1:ℝ)^S*primary S x y := by
  unfold primary;rw [←mul_pow];ring_nf
theorem cyclic_even (m : ℕ) (x y : ℝ) : cyclicPrimary (2*m) x y=primary (2*m) x y := by
  rw [cyclicPrimary,swap_primary (2*m) x y];simp
theorem cyclic_odd (m : ℕ) (x y : ℝ) : cyclicPrimary (2*m+1) x y=0 := by
  rw [cyclicPrimary,swap_primary (2*m+1) x y];simp [pow_succ]

theorem shift_numerator (S : ℕ) (a x y : ℝ) :
    2*primary S x y-primary S ((1-a)*x+a*y) y-primary S x ((1-a)*y+a*x)=
    2*(1-(1-a)^S)*primary S x y := by
  unfold primary
  rw [show (1-a)*x+a*y-y=(1-a)*(x-y) by ring,show x-((1-a)*y+a*x)=(1-a)*(x-y) by ring,mul_pow]
  ring

theorem removable (S : ℕ) {a : ℝ} (ha : a≠0) :
    (1-(1-a)^S)/a=∑ j∈range S,(1-a)^j := by
  apply (div_eq_iff ha).2
  have h:=geom_sum_mul_add (-a) S
  rw [show -a+1=1-a by ring] at h
  linarith

theorem beta_integral (S : ℕ) : (∫ a in 0..1,(1-(1-a)^S)/a)=(harmonic S:ℝ) := by
  calc
    _ = ∫ a in 0..1,∑ j∈range S,(1-a)^j :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun _ h=>removable S h.1.ne')
    _ = ∑ j∈range S,∫ a in 0..1,(1-a)^j := by
      rw [intervalIntegral.integral_finsetSum (f:=fun j a=>(1-a)^j)
        (fun j _=>(show Continuous (fun a : ℝ=>(1-a)^j) by fun_prop).intervalIntegrable 0 1)]
    _ = _ := by
      unfold harmonic
      push_cast
      apply Finset.sum_congr rfl;intro j _
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ=>t^j) 1]
      simp [integral_pow,one_div]

theorem measured_line (S : ℕ) (x y : ℝ) :
    lineKernel (primary S) x y=2*(harmonic S:ℝ)*primary S x y := by
  unfold lineKernel
  simp only [shift_numerator]
  have e (a : ℝ) : 2*(1-(1-a)^S)*primary S x y/a=(2*primary S x y)*((1-(1-a)^S)/a) := by ring
  simp only [e,intervalIntegral.integral_const_mul,beta_integral]
  ring

theorem flipped_kernel (f : ℝ→ℝ→ℝ) (x y : ℝ) :
    lineKernel (fun u v=>f v u) y x=lineKernel f x y := by
  unfold lineKernel;apply intervalIntegral.integral_congr;intro a _;ring
/-- The sum of the two oriented bonds on a physical cyclic length-two scalar trace. -/
theorem twist_two (S : ℕ) (x y : ℝ) :
    periodicKernel (primary S) x y=4*(harmonic S:ℝ)*primary S x y := by
  rw [periodicKernel,flipped_kernel (primary S) x y,measured_line];ring

def oneLoop (coupling : ℝ) (S : ℕ) := coupling/(8*π^2)*(4*(harmonic S:ℝ))

theorem physical_ratio (coupling : ℝ) : Tendsto (fun m : ℕ=>oneLoop coupling (2*m)/Real.log (2*(m:ℝ)))
    atTop (𝓝 (coupling/(2*π^2))) := by
  have nat : Tendsto (fun m : ℕ=>2*m) atTop atTop :=
    tendsto_atTop_mono (f:=fun m : ℕ=>m) (fun m=>by omega) tendsto_id
  have logNat:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have L:=logNat.comp nat
  have H:=Real.tendsto_harmonic_sub_log.comp nat
  have Z:=H.mul (tendsto_inv_atTop_zero.comp L)
  simp only [Function.comp_def,mul_zero,add_zero,Nat.cast_mul,Nat.cast_ofNat] at Z L
  have V:=((tendsto_const_nhds (x:=coupling/(2*π^2))).mul ((tendsto_const_nhds (x:=(1:ℝ))).add Z))
  simp only [add_zero,mul_one] at V
  apply V.congr'
  filter_upwards [L.eventually_gt_atTop 0] with m h
  try dsimp only
  unfold oneLoop
  field_simp [h.ne',Real.pi_ne_zero];ring

end AdS5CFT4.Perturbative.SL2
#print axioms AdS5CFT4.Perturbative.SL2.twist_two
#print axioms AdS5CFT4.Perturbative.SL2.physical_ratio

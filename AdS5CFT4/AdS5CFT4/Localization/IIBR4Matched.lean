import AdS5CFT4.Localization.IIBR4Fourier
import AdS5CFT4.Localization.IIBR4Saddle
/-! # Full even axion mode, its D-instanton prefactor and classical action
The cosine coefficient is the complex chiral coefficient since the
*actual* positive lattice is reflection symmetric. Its own coefficient
is independent of (and not identified with) the finite-SU(2) response. -/
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.IIBR4Matched
open IIBR4Lattice IIBR4Constant IIBR4Projector IIBR4Heat IIBR4Fourier

theorem even_row (a t : ℝ) : periodize a (-t)=periodize a t := by
  unfold periodize;nth_rw 1 [←tsum_comp_neg];apply tsum_congr;intro d;unfold weight;push_cast;rw [←neg_add,neg_sq]
theorem reflected {y : ℝ} (hy : 0<y) (x : ℝ) : E (point (1-x) y hy)=E (point x y hy) := by
  rw [split _ y hy,split _ y hy];apply tsum_congr;intro c;rw [show 1-x=(-x)+1 by ring,line_period y c];unfold line;rw [mul_neg,even_row]

theorem sin_zero {y : ℝ} (hy : 0<y) : (∫x in (0:ℝ)..1,sin (2*π*x)*E (point x y hy))=0 := by
  let f := fun x : ℝ ↦sin (2*π*x)*E (point x y hy)
  have R := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  have S (x : ℝ) : f (1-x)= -f x := by unfold f;rw [reflected hy,show 2*π*(1-x)=2*π-2*π*x by ring,sin_two_pi_sub];ring
  simp_rw [S] at R;rw [intervalIntegral.integral_neg,sub_self,sub_zero] at R;change (∫x in (0:ℝ)..1,f x)=0;linarith

/-- Weak string-coupling limit of the chiral k=+1 coefficient after
removing e^{-2π/g_s}. The prefactor 4π is obtained here from the complete
lattice Fourier transform, not imported from a D-brane computation. -/
theorem semiclassical : Tendsto (fun y : ℝ ↦if h : 0<y then exp (2*π*y)*unitCharge y h else 0) atTop (𝓝 (4*π)) := by
  have P : Tendsto (fun y : ℝ ↦2*π*y) atTop atTop := (tendsto_const_mul_atTop_of_pos (by positivity : 0<2*π)).2 tendsto_id
  have T := (IIBR4Saddle.limit.comp P).const_mul (4*sqrt π)
  have limitId : 4*sqrt π*sqrt π=4*π := by nlinarith only [Real.sq_sqrt pi_pos.le]
  rw [limitId] at T;apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp only [dif_pos hy,Function.comp_apply,first hy]
  rw [show 2*(2*π*y)=4*(π*y) by ring,sqrt_mul (by norm_num : 0≤(4:ℝ)),sqrt_mul pi_pos.le,show sqrt 4=2 by norm_num]
  have S := Real.sq_sqrt pi_pos.le
  linear_combination (norm:=ring_nf) 8*exp (2*π*y)*sqrt y*K₁ (2*π*y)*S
#print axioms sin_zero
#print axioms semiclassical
end AdS5CFT4.Localization.IIBR4Matched

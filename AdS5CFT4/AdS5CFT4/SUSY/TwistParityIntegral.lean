import AdS5CFT4.SUSY.TwistParityTrace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Actual absolutely convergent 3d parity-odd bubble radial
integral at zero external momentum. Normalization 4π/(2π)^3
is the ordinary three-dimensional radial measure. Together
with literal numerator and adjoint trace it gives the
single-fermion parity-odd level magnitude. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace AdS5CFT4.SUSY.ParityLoop
def kernel(a r:ℝ):ℝ:=r^2/(r^2+a^2)^2
def prim(a r:ℝ):ℝ:=Real.arctan (r/a)/(2*a)-r/(2*(r^2+a^2))
theorem primD{a:ℝ}(ha:0<a)(r:ℝ):HasDerivAt (prim a) (kernel a r) r:=by
 have H:(r^2+a^2:ℝ)≠0:=by positivity
 have A:=((Real.hasDerivAt_arctan _).comp r ((hasDerivAt_id' r).div_const a)).div_const (2*a)
 have B:HasDerivAt (fun x:ℝ=>2*(x^2+a^2)) (2*(2*r)) r:=by
  convert ((((hasDerivAt_id' r).pow 2).add_const (a^2)).const_mul 2) using 1 <;>simp <;>ring
 have E:HasDerivAt (fun t:ℝ=>Real.arctan (t/a)/(2*a)-t/(2*(t^2+a^2))) _ r:=
  A.sub ((hasDerivAt_id' r).div B (mul_ne_zero (by norm_num) H))
 convert E using 1
 · rfl
 · unfold kernel
   try simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat]
   have J:1+(r/a)^2≠0:=by positivity
   field_simp [ha.ne',H,J] <;>ring
lemma tail_rat{a:ℝ}(ha:0<a):Tendsto (fun r:ℝ=>r/(2*(r^2+a^2))) atTop (𝓝 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
       (show Tendsto (fun r:ℝ=>1/(2*r)) atTop (𝓝 0) from by
         convert (tendsto_inv_atTop_zero.const_mul (1/2:ℝ)) using 1 <;>simp [div_eq_mul_inv,mul_comm])
 · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
   positivity
 · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
   apply (div_le_div_iff₀ (by positivity) (by positivity)).2
   nlinarith [sq_nonneg a]
lemma prim_limit{a:ℝ}(ha:0<a):Tendsto (prim a) atTop (𝓝 (π/(4*a))):=by
 have H:Tendsto (fun r:ℝ=>r/a) atTop atTop:=tendsto_id.atTop_div_const ha
 have P: Tendsto (fun r:ℝ=>arctan (r/a)/(2*a)) atTop (𝓝 ((π/2)/(2*a))):=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp H).div_const _
 convert P.sub (tail_rat ha) using 1
 · rfl
 · simp only [sub_zero]
   ring
theorem radial_integral{a:ℝ}(ha:0<a):∫ r in Ioi (0:ℝ),kernel a r=π/(4*a):=by
 have H:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun r _=>primD (a:=a) ha r)
    (fun r _=>by unfold kernel;positivity) (prim_limit ha)
 simpa [prim] using H
def bubble(m:ℝ):ℝ:=(4*π/(2*π)^3)*∫r in Ioi (0:ℝ),kernel |m| r
theorem bubble_value{m:ℝ}(hm:m≠0):bubble m=1/(8*π*|m|):=by
 rw [bubble,radial_integral (abs_pos.mpr hm)]
 field_simp [Real.pi_ne_zero,abs_ne_zero.mpr hm] <;>ring
/-- With the sign and Fourier convention in the 3d effective
quadratic action, twice the CS coefficient gives the polarization
coefficient. The color trace 2N is already derived. -/
def oddCoefficient(N:ℕ)(m:ℝ):ℝ:= -(2*m)*bubble m*(2*(N:ℝ))
theorem level_positive{m:ℝ}(hm:0<m)(N:ℕ):
 2*π*oddCoefficient N m= -(N:ℝ):=by
 rw [oddCoefficient,bubble_value hm.ne',abs_of_pos hm]
 field_simp [Real.pi_ne_zero,hm.ne'] <;>ring
theorem level_negative{m:ℝ}(hm:m<0)(N:ℕ):
 2*π*oddCoefficient N m=(N:ℝ):=by
 rw [oddCoefficient,bubble_value hm.ne,abs_of_neg hm]
 field_simp [Real.pi_ne_zero,hm.ne] <;>ring
#print axioms radial_integral
#print axioms bubble_value
#print axioms level_positive
#print axioms level_negative
end AdS5CFT4.SUSY.ParityLoop

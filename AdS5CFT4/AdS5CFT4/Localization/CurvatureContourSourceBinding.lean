import AdS5CFT4.Localization.CurvatureContourBessel
import Mathlib.Analysis.Calculus.DSlope
/-! Bind normalized S0,S1 to the literal unscaled Bessel sums of the
source, including the starting index n=1. The normalized hyperbolic
sine likewise has its true continuous value at g=0. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.WilsonZeros
open AdS5CFT4.Localization.DefectBPS

def sourceI(n:ℕ)(g:ℝ):ℂ:=((a g)^n*shiftBessel n (uArg g):ℝ)
def sourceS0(g t:ℝ):ℂ:=∑'n:ℕ,sourceI (2*n+3) g*char (-(2*(n:ℤ)+3)) t
def sourceS1(g t:ℝ):ℂ:=∑'n:ℕ,((2*(n:ℂ)+2)/Real.pi)*sourceI (2*n+2) g*char (-(2*(n:ℤ)+2)) t

lemma source_i1(g:ℝ):sourceI 1 g=(g:ℂ)*b1 g:=by
  unfold sourceI b1 a
  push_cast
  ring
lemma source_i2(g:ℝ):sourceI 2 g=(g:ℂ)^2*b2 g:=by
  unfold sourceI b2 a
  push_cast
  ring

lemma scaled_power(g:ℝ)(n k:ℕ):
    a g^(2*n+k)=g^k*(2*Real.pi)^k*(uArg g)^n:=by
  rw [pow_add,pow_mul]
  change ((a g)^2)^n*(a g)^k= g^k*(2*Real.pi)^k*((a g)^2)^n
  rw [show (a g)^k=(2*Real.pi)^k*g^k by unfold a;rw [mul_pow]]
  ring

lemma source_s0(g t:ℝ):sourceS0 g t=(g:ℂ)^3*s0N (g,t):=by
  unfold sourceS0 s0N
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  unfold sourceI s0Term
  simp only [Prod.fst,Prod.snd]
  rw [scaled_power g n 3]
  push_cast
  ring

lemma source_s1(g t:ℝ):sourceS1 g t=(g:ℂ)^2*s1N (g,t):=by
  unfold sourceS1 s1N
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  unfold sourceI s1Term
  simp only [Prod.fst,Prod.snd]
  rw [scaled_power g n 2]
  push_cast
  ring

lemma b1_ne(g:ℝ):b1 g≠0:=by
  unfold b1
  apply Complex.ofReal_ne_zero.mpr
  have U:0 ≤ uArg g:=sq_nonneg _
  exact (mul_pos (by positivity) (shift_positive 1 U)).ne'

def hN(g t:ℝ):ℂ:=2*Real.pi*wave t*dslope Complex.sinh 0 (2*Real.pi*(g:ℂ)*wave t)
lemma hN_bind(g t:ℝ):Complex.sinh (2*Real.pi*(g:ℂ)*wave t)=(g:ℂ)*hN g t:=by
  have H:=sub_smul_dslope Complex.sinh 0 (2*Real.pi*(g:ℂ)*wave t)
  simp only [sub_zero,Complex.sinh_zero,smul_eq_mul] at H
  unfold hN
  linear_combination -H

lemma hN_zero(t:ℝ):hN 0 t=2*Real.pi*wave t:=by
  unfold hN
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,dslope_same]
  rw [(Complex.hasDerivAt_sinh 0).deriv,Complex.cosh_zero,mul_one]

lemma sinh_slope_cont:Continuous (dslope Complex.sinh 0):=by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases H:z=0
  · subst z;exact continuousAt_dslope_same.mpr (Complex.hasDerivAt_sinh 0).differentiableAt
  · exact (continuousAt_dslope_of_ne H).2 Complex.continuous_sinh.continuousAt
@[fun_prop] lemma hN_cont:Continuous (fun p:ℝ×ℝ=>hN p.1 p.2):=by
  unfold hN
  have C:Continuous (fun p:ℝ×ℝ=>2*Real.pi*(p.1:ℂ)*wave p.2):=by fun_prop
  exact ((continuous_const.mul (wave_cont.comp continuous_snd))).mul (sinh_slope_cont.comp C)

#print axioms source_s0
#print axioms source_s1
#print axioms hN_bind
end AdS5CFT4.Localization.CurvatureContour

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
/-! # The physical 5d Maxwell charge-detector profile
P(z,r)=z²/(π(z²+r²)²). Write x=r² in the two actual transverse
boundary directions; their flat Laplacian is 4(∂x+x∂x²).
The radial AdS Maxwell operator is ∂z²−z⁻¹∂z, not the massless scalar
AdS radial operator. Both derivative directions and the normalized
transverse radial integral are computed on the open domain. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ChargeDetector
def D(z x:ℝ):=z^2+x
def P(z x:ℝ):=z^2/(D z x)^2
def pz(z x:ℝ):=2*z/(D z x)^2-4*z^3/(D z x)^3
def pzz(z x:ℝ):=2/(D z x)^2-20*z^2/(D z x)^3+24*z^4/(D z x)^4
def px(z x:ℝ):= -2*z^2/(D z x)^3
def pxx(z x:ℝ):=6*z^2/(D z x)^4
theorem dz(z x:ℝ)(h:D z x≠0):HasDerivAt (fun u↦P u x) (pz z x) z:=by
  have E:HasDerivAt (fun u:ℝ↦D u x) (2*z) z:=by simpa [D] using (((hasDerivAt_id z).pow 2).add_const x)
  convert ((hasDerivAt_id z).pow 2).div (E.pow 2) (pow_ne_zero 2 h) using 1
  · rfl
  · simp [pz];field_simp [h] <;>ring
theorem dzz(z x:ℝ)(h:D z x≠0):HasDerivAt (fun u↦pz u x) (pzz z x) z:=by
  have E:HasDerivAt (fun u:ℝ↦D u x) (2*z) z:=by simpa [D] using (((hasDerivAt_id z).pow 2).add_const x)
  have H:=(((hasDerivAt_id z).const_mul 2).div (E.pow 2) (pow_ne_zero 2 h)).sub ((((hasDerivAt_id z).pow 3).const_mul 4).div (E.pow 3) (pow_ne_zero 3 h))
  convert H using 1
  · rfl
  · simp [pzz];field_simp [h] <;>ring
theorem dx(z x:ℝ)(h:D z x≠0):HasDerivAt (P z) (px z x) x:=by
  have E:HasDerivAt (D z) 1 x:=by change HasDerivAt (fun t:ℝ↦z^2+t) 1 x;simpa using ((hasDerivAt_id x).const_add (z^2))
  convert (hasDerivAt_const x (z^2)).div (E.pow 2) (pow_ne_zero 2 h) using 1
  · rfl
  · simp [px];field_simp [h] <;>ring
theorem dxx(z x:ℝ)(h:D z x≠0):HasDerivAt (px z) (pxx z x) x:=by
  have E:HasDerivAt (D z) 1 x:=by change HasDerivAt (fun t:ℝ↦z^2+t) 1 x;simpa using ((hasDerivAt_id x).const_add (z^2))
  convert (hasDerivAt_const x (-2*z^2)).div (E.pow 3) (pow_ne_zero 3 h) using 1
  · rfl
  · simp [pxx];field_simp [h] <;>ring
theorem harmonic {z x:ℝ}(h:0<z)(u:0≤x):pzz z x-pz z x/z+4*(px z x+x*pxx z x)=0:=by
  have E:D z x≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos h) u).ne'
  unfold pzz pz px pxx;field_simp [E,h.ne'];unfold D;ring
def radialMass(z r:ℝ):=2*z^2*r/(z^2+r^2)^2
def prim(z r:ℝ):=1-z^2/(z^2+r^2)
theorem primD {z:ℝ}(h:0<z)(r:ℝ):HasDerivAt (prim z) (radialMass z r) r:=by
  have H:z^2+r^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)).ne'
  convert ((hasDerivAt_const r (z^2)).div (((hasDerivAt_id r).pow 2).const_add (z^2)) H).const_sub 1 using 1
  · rfl
  · simp [radialMass];field_simp [H] <;>ring
theorem unit_mass {z:ℝ}(h:0<z):(∫r in Ioi (0:ℝ),radialMass z r)=1:=by
  have T0:Tendsto (fun r:ℝ↦r^2) atTop atTop:=tendsto_pow_atTop (by decide : 2≠0)
  have T:Tendsto (fun r:ℝ↦z^2+r^2) atTop atTop:=tendsto_atTop_mono (fun r↦le_add_of_nonneg_left (sq_nonneg z)) T0
  have L:Tendsto (prim z) atTop (𝓝 1):=by
    have V:=((tendsto_inv_atTop_zero.comp T).const_mul (z^2))
    change Tendsto (fun r:ℝ↦1-z^2/(z^2+r^2)) atTop (𝓝 1)
    simpa [div_eq_mul_inv,Function.comp_apply] using ((tendsto_const_nhds (x:=(1:ℝ))).sub V)
  have J:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun r _↦primD h r)
    (fun r hr↦by unfold radialMass;exact div_nonneg (by positivity [mem_Ioi.mp hr]) (sq_nonneg _)) L
  simpa [prim,h.ne'] using J
#print axioms harmonic
#print axioms unit_mass
end AdS5CFT4.SUSY.ChargeDetector

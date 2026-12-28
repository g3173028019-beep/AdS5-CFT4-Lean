import AdS5CFT4.Protected.TenGreenLocalScale
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! Independently check that the limiting kernel is the genuine
mass-one Euclidean five-dimensional radial fundamental solution:
ordinary massive KG on s>0 and normalized S4 inward flux at zero.
The local radial density is from the actual ordinary ℝ5 unit sphere. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Real Filter Set MeasureTheory
open scoped Topology

def flatFirst(s:ℝ):ℝ:=-exp (-s)*(s^2+3*s+3)/(8*π^2*s^4)

lemma flat_derivative{s:ℝ}(hs:0<s):HasDerivAt flat (flatFirst s) s:=by
 have E:=((Real.hasDerivAt_exp (-s)).comp s ((hasDerivAt_id s).neg))
 have N:=E.mul ((hasDerivAt_id s).add_const 1)
 have D:=((hasDerivAt_id s).pow 3).const_mul (8*π^2)
 have H:=N.div D (by simp;positivity)
 convert H using 1
 · funext x;unfold flat;simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,id_eq,Pi.add_apply] <;>ring
 · unfold flatFirst
   simp only [id_eq,mul_one,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Function.comp_apply,Pi.mul_apply,Pi.add_apply]
   field_simp [pi_ne_zero,hs.ne'] <;>ring

lemma flat_second{s:ℝ}(hs:0<s):
 HasDerivAt flatFirst (exp (-s)*(s^3+5*s^2+12*s+12)/(8*π^2*s^5)) s:=by
 have E:=((Real.hasDerivAt_exp (-s)).comp s ((hasDerivAt_id s).neg)).neg
 have N:=E.mul ((((hasDerivAt_id s).pow 2).add ((hasDerivAt_id s).const_mul 3)).add_const 3)
 have D:=((hasDerivAt_id s).pow 4).const_mul (8*π^2)
 have H:=N.div D (by simp;positivity)
 convert H using 1
 · funext x;unfold flatFirst;simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,id_eq,Pi.add_apply,Pi.neg_apply] <;>ring
 · simp only [id_eq,mul_one,Pi.neg_apply,Pi.pow_apply,Pi.add_apply,Nat.cast_ofNat,Function.comp_apply,Pi.mul_apply]
   field_simp [pi_ne_zero,hs.ne'] <;>ring

theorem actual_flat_KG{s:ℝ}(hs:0<s):
 deriv (deriv flat) s+4/s*deriv flat s=flat s:=by
 have H:deriv flat=ᶠ[𝓝 s]flatFirst:=by
   filter_upwards [Ioi_mem_nhds hs] with u hu
   exact (flat_derivative hu).deriv
 rw [H.deriv_eq,(flat_derivative hs).deriv,(flat_second hs).deriv]
 unfold flat flatFirst
 field_simp [pi_ne_zero,hs.ne'] <;>ring

abbrev V5:=EuclideanSpace ℝ (Fin 5)
def sphere4Area:ℝ:=((volume:Measure V5).toSphere).real univ
theorem true_area:sphere4Area=8*π^2/3:=by
 unfold sphere4Area
 rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ V5=5 by simp [V5]]
 unfold Measure.real
 rw [InnerProductSpace.volume_ball_of_dim_odd (k:=2) (show Module.finrank ℝ V5=2*2+1 by simp [V5]) _ _]
 norm_num [Nat.doubleFactorial,ENNReal.toReal_ofReal (by positivity:0≤π^2*2^3/15)] <;>
 rw [ENNReal.toReal_ofReal (by positivity)] <;>ring

def radialFlux(s:ℝ):ℝ:= -sphere4Area*s^4*deriv flat s

theorem actual_unit_flux:Tendsto radialFlux (𝓝[>] (0:ℝ)) (𝓝 1):=by
 let f:=fun s:ℝ=>exp (-s)*(s^2+3*s+3)/3
 have C:Continuous f:=by unfold f;fun_prop
 have V:f 0=1:=by norm_num [f]
 have T:=C.continuousAt (x:=(0:ℝ))
 have E:Tendsto f (𝓝 0) (𝓝 (f 0)):=T
 rw [V] at E
 apply (E.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with s h
 have hs:0<s:=h
 unfold radialFlux f
 rw [true_area,(flat_derivative hs).deriv,flatFirst]
 field_simp [pi_ne_zero,hs.ne'] <;>ring

#print axioms actual_flat_KG
#print axioms true_area
#print axioms actual_unit_flux
end AdS5CFT4.Protected.TenGreen.Local

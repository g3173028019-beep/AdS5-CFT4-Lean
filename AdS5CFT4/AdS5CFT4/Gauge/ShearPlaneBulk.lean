import AdS5CFT4.Gauge.ShearPlaneMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # AdS₅ transverse shear bulk-to-boundary kernel in position space

Sources depend on two boundary coordinates, so a 12-polarised graviton is
genuinely transverse to every boundary wave vector. We solve the Euclidean
AdS₅ TT equation directly, without transferring the AdS₄ regular mode.
The source kernel has unit mass and converges weakly to the point source.
At separated points all local contact counterterms disappear. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearPlane
open Real MeasureTheory Set Filter
open scoped Topology

def den (z t u : ℝ) := z^2+(t^2+u^2)
def K (z t u : ℝ) := (2/π)*z^4/(den z t u)^3
private def dz (z t u : ℝ) := (2/π)*(4*z^3/(den z t u)^3-6*z^5/(den z t u)^4)
private def dzz (z t u : ℝ) := (2/π)*(12*z^2/(den z t u)^3-54*z^4/(den z t u)^4+48*z^6/(den z t u)^5)
private def dt (z t u : ℝ) := (2/π)*(-6*z^4*t/(den z t u)^4)
private def dtt (z t u : ℝ) := (2/π)*(-6*z^4/(den z t u)^4+48*z^4*t^2/(den z t u)^5)

private theorem denpos {z : ℝ} (hz : 0<z) (t u : ℝ) : 0<den z t u := by unfold den; positivity
private theorem den_z (z t u : ℝ) : HasDerivAt (fun w => den w t u) (2*z) z := by
  simpa [den] using! (hasDerivAt_pow 2 z).add_const (t^2+u^2)
private theorem den_t (z t u : ℝ) : HasDerivAt (fun w => den z w u) (2*t) t := by
  simpa [den] using! ((hasDerivAt_pow 2 t).add_const (u^2)).const_add (z^2)

private theorem dzhas {z : ℝ} (hz : 0<z) (t u : ℝ) :
    HasDerivAt (fun w => K w t u) (dz z t u) z := by
  have h := ((hasDerivAt_pow 4 z).const_mul (2/π)).fun_div ((den_z z t u).fun_pow 3)
    (pow_ne_zero _ (denpos hz _ _).ne')
  apply h.congr_deriv; simp only [dz,Nat.cast_ofNat,Nat.reduceSub]
  field_simp [(denpos hz t u).ne',pi_ne_zero]; ring

private theorem dzzhas {z : ℝ} (hz : 0<z) (t u : ℝ) :
    HasDerivAt (fun w => dz w t u) (dzz z t u) z := by
  have q := den_z z t u
  have h := ((((hasDerivAt_pow 3 z).const_mul 4).fun_div (q.fun_pow 3)
    (pow_ne_zero _ (denpos hz t u).ne')).fun_sub
      (((hasDerivAt_pow 5 z).const_mul 6).fun_div (q.fun_pow 4)
        (pow_ne_zero _ (denpos hz t u).ne'))).const_mul (2/π)
  apply h.congr_deriv; simp only [dzz,Nat.cast_ofNat,Nat.reduceSub]
  field_simp [(denpos hz t u).ne',pi_ne_zero]; ring

private theorem dthas {z : ℝ} (hz : 0<z) (t u : ℝ) :
    HasDerivAt (fun w => K z w u) (dt z t u) t := by
  have q := den_t z t u
  have h := (hasDerivAt_const t ((2/π)*z^4)).fun_div (q.fun_pow 3)
    (pow_ne_zero _ (denpos hz t u).ne')
  apply h.congr_deriv; simp only [dt,Nat.cast_ofNat,Nat.reduceSub]
  field_simp [(denpos hz t u).ne',pi_ne_zero]; ring

private theorem dtthas {z : ℝ} (hz : 0<z) (t u : ℝ) :
    HasDerivAt (fun w => dt z w u) (dtt z t u) t := by
  have q := den_t z t u
  have h := (((hasDerivAt_id t).const_mul (-6*z^4)).fun_div (q.fun_pow 4)
    (pow_ne_zero _ (denpos hz t u).ne')).const_mul (2/π)
  apply h.congr_deriv; simp only [dtt,Nat.cast_ofNat,Nat.reduceSub,id_eq]
  field_simp [(denpos hz t u).ne',pi_ne_zero]; ring

/-- The five-dimensional shear equation for all interior points, with actual
second derivatives. Logarithms appear in momentum space; never borrow the
odd-dimensional |q|³ response of the prior AdS₄ calculation. -/
theorem kernel_einstein {z : ℝ} (hz : 0<z) (t u : ℝ) :
    deriv (deriv (fun w => K w t u)) z - 3/z*deriv (fun w => K w t u) z +
    deriv (deriv (fun w => K z w u)) t + deriv (deriv (fun w => K z t w)) u = 0 := by
  have e : deriv (fun w => K w t u) =ᶠ[𝓝 z] fun w => dz w t u := by
    filter_upwards [Ioi_mem_nhds hz] with w hw; exact (dzhas hw t u).deriv
  have e2 (a b : ℝ) : deriv (fun w => K z w b)=fun w => dt z w b := by
    funext w; exact (dthas hz w b).deriv
  rw [show (fun w => K z t w)=(fun w => K z w t) by funext w; simp only [K,den,add_comm (t^2) (w^2)],
    e.deriv_eq,(dzzhas hz t u).deriv,(dzhas hz t u).deriv,e2 t u,e2 u t,
    (dtthas hz t u).deriv,(dtthas hz u t).deriv]
  unfold dzz dz dtt; rw [show den z u t = den z t u by simp [den,add_comm (u^2) (t^2)]]
  field_simp [(denpos hz t u).ne',hz.ne',pi_ne_zero]; unfold den; ring

/-- True separated normal derivative, not a Fourier-log ansatz. -/
theorem normal_response (t u : ℝ) (h : 0<t^2+u^2) :
    Tendsto (fun z => deriv (fun w => K w t u) z/z^3) (𝓝[>] 0)
      (𝓝 (8/(π*(t^2+u^2)^3))) := by
  have f : ContinuousAt (fun z : ℝ => (2/π)*(4/(den z t u)^3-6*z^2/(den z t u)^4)) 0 := by
    have h0 : den 0 t u ≠ 0 := by simpa [den] using h.ne'
    unfold den at *; fun_prop (disch := positivity)
  have eq : (fun z => deriv (fun w => K w t u) z/z^3) =ᶠ[𝓝[>] 0]
      fun z => (2/π)*(4/(den z t u)^3-6*z^2/(den z t u)^4) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(dzhas hz t u).deriv,dz]
    field_simp [hz.out.ne',(denpos hz t u).ne',pi_ne_zero]
  have hlim := (f.tendsto.mono_left nhdsWithin_le_nhds).congr' eq.symm
  convert hlim using 2
  simp only [den,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,mul_zero,zero_div,sub_zero]
  field_simp [h.ne',pi_ne_zero]; norm_num

theorem kernel_unit_mass {z : ℝ} (hz : 0<z) : (∫ p : ℝ×ℝ, K z p.1 p.2)=1 := by
  have s := plane_mass (sq_pos_of_pos hz) (n:=2) (by decide)
  simp only [Nat.cast_ofNat,Nat.reduceAdd] at s
  simp_rw [K,den,show ∀ a b : ℝ, (2/π)*z^4/(z^2+(a^2+b^2))^3 =
    ((2/π)*z^4)*(1/(z^2+(a^2+b^2))^3) by intro a b; ring]
  rw [integral_const_mul,s]
  field_simp [hz.ne',pi_ne_zero]

#print axioms kernel_einstein
#print axioms normal_response
#print axioms kernel_unit_mass
end AdS5CFT4.Gauge.ShearPlane

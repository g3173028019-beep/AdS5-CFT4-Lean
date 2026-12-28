import AdS5CFT4.SUSY.PPWaveDynamicCurrent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Coordinate derivative binding for the actual Noether density.
For each real component of an odd field, the local linear
conservation theorem follows from genuine products and finite
sums, with no unspecified differentiation across field products.
The circle integral of the time derivative is rigorously zero
under continuous spatial flux derivative and periodicity. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open PestunLocal (I8)
set_option backward.isDefEq.respectTransparency true
lemma slash_derivative(x:ℝ→X8)(dx:X8)(t:ℝ)(a b:I8)
 (h:∀i,HasDerivAt (fun u=>x u i) (dx i) t):
 HasDerivAt (fun u=>slash (x u) a b) (slash dx a b) t:=by
 simp only [slash,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
 exact HasDerivAt.fun_sum (fun i _=>(h i).mul_const (gBar i a b))
lemma act_derivative(A:ℝ→M8)(u:ℝ→X8)(dA:M8)(du:X8)(t:ℝ)(i:I8)
 (hA:∀a b,HasDerivAt (fun r=>A r a b) (dA a b) t)
 (hu:∀a,HasDerivAt (fun r=>u r a) (du a) t):
 HasDerivAt (fun r=>act (A r) (u r) i) (act dA (u t) i+act (A t) du i) t:=by
 have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun a (_:a∈Finset.univ)=>(hA i a).mul (hu a))
 convert H using 1 <;>simp [act,smul_eq_mul,Finset.sum_add_distrib,add_comm,Pi.mul_apply]
lemma bilinear_derivative(x u:ℝ→X8)(dx du:X8)(t:ℝ)(i:I8)
 (hx:∀a,HasDerivAt (fun r=>x r a) (dx a) t)
 (hu:∀a,HasDerivAt (fun r=>u r a) (du a) t):
 HasDerivAt (fun r=>act (slash (x r)) (u r) i)
  (act (slash dx) (u t) i+act (slash (x t)) du i) t:=
 act_derivative _ _ _ _ _ _ (fun a b=>slash_derivative x dx t a b hx) hu
lemma Pi_derivative(u:ℝ→X8)(du:X8)(t:ℝ)(i:I8)
 (hu:∀a,HasDerivAt (fun r=>u r a) (du a) t):
 HasDerivAt (fun r=>act PiCh (u r) i) (act PiCh du i) t:=by
 have H:=act_derivative (fun _=>PiCh) u 0 du t i
    (fun a b=>hasDerivAt_const t (PiCh a b)) hu
 simpa [act] using H
-- A density with kinetic sign k and RR coefficient b, encompassing both
-- actual Q currents and their fluxes without duplicating calculus.
def density(k m:ℝ)(x p dx:X8)(u v:X8):X8:=
 act (slash (p+k • dx)) u+m • act (slash x) (act PiCh v)
def densityDerivative(k m:ℝ)(x p dx xp pp dxp u v up vp:X8):X8:=
 act (slash (pp+k • dxp)) u+act (slash (p+k • dx)) up+
 m • (act (slash xp) (act PiCh v)+act (slash x) (act PiCh vp))
theorem actual_density_deriv(k m:ℝ)(x p dx u v:ℝ→X8)
 (xp pp dxp up vp:X8)(t:ℝ)(i:I8)
 (hx:∀a,HasDerivAt (fun r=>x r a) (xp a) t)
 (hp:∀a,HasDerivAt (fun r=>p r a) (pp a) t)
 (hdx:∀a,HasDerivAt (fun r=>dx r a) (dxp a) t)
 (hu:∀a,HasDerivAt (fun r=>u r a) (up a) t)
 (hv:∀a,HasDerivAt (fun r=>v r a) (vp a) t):
 HasDerivAt (fun r=>density k m (x r) (p r) (dx r) (u r) (v r) i)
   (densityDerivative k m (x t) (p t) (dx t) xp pp dxp (u t) (v t) up vp i) t:=by
 have E(a:I8):HasDerivAt (fun r=>(p r+k • dx r) a) ((pp+k • dxp) a) t:=by
  convert (hp a).add ((hdx a).const_mul k) using 1 <;>rfl
 have A:=bilinear_derivative (fun r=>p r+k • dx r) u (pp+k • dxp) up t i E hu
 have B:=bilinear_derivative x (fun r=>act PiCh (v r)) xp (act PiCh vp) t i hx
   (fun a=>Pi_derivative v vp t a hv)
 convert A.add (B.const_mul m) using 1 <;>rfl
theorem periodic_flux_integral(c T:ℝ)(flux g dq:ℝ→ℝ)
 (D:∀s,HasDerivAt flux (g s) s)(C:Continuous g)(P:flux T=flux 0)
 (eq:∀s,dq s=c*g s):
 (∫s in 0..T,dq s)=0:=by
 have H:∫s in 0..T,g s=0:=by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (C.intervalIntegrable _ _),P,sub_self]
 simp only [eq,intervalIntegral.integral_const_mul,H,mul_zero]
#print axioms actual_density_deriv
#print axioms periodic_flux_integral
end AdS5CFT4.SUSY.PPWaveDynamical

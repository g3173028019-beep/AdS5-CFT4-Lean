import AdS5CFT4.Gauge.CylinderSphaleronKink
import AdS5CFT4.Gauge.CylinderSphaleronGauge
/-! Actual Euclidean cylinder→punctured flat R4 conformal chart.
Use X=r conj(q) and r=exp(t/R): the conjugation fixes the same
orientation as the regular BPST eta convention with scalar x₃.
The metric pullback is measured for arbitrary tangent directions. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron.Weyl
open Quaternion Real
open scoped Quaternion
def radius(R t:ℝ):ℝ:=Real.exp (t/R)
def position(R t:ℝ)(q:ℍ[ℝ]):ℍ[ℝ]:=radius R t • star q
def tangent(R t u:ℝ)(q v:ℍ[ℝ]):ℍ[ℝ]:=
    (radius R t/R*u) • star q+radius R t • star v
def starLin : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun:=star
  map_add' q v:=star_add q v
  map_smul' c q:=Quaternion.star_smul c q
theorem actual_tangent(R t u:ℝ)(q v:ℍ[ℝ]):
    HasDerivAt (fun s:ℝ=>position R (t+s*u) (q+s • v)) (tangent R t u q v) 0:=by
  have J:HasDerivAt (fun s:ℝ=>t+s*u) u 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add t
  have A:HasDerivAt (fun s:ℝ=>radius R (t+s*u)) (radius R t/R*u) 0:=by
    apply (J.div_const R).exp.congr_deriv
    simp [radius]
    ring
  have Q:HasDerivAt (fun s:ℝ=>q+s • v) v 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q
  have S:=starLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 Q
  apply (A.smul S).congr_deriv
  change radius R (t+0*u) • star v+(radius R t/R*u) • star (q+0 • v)=_
  simp [tangent,add_comm]
theorem actual_radius(R t:ℝ)(q:ℍ[ℝ])(hq:Quaternion.normSq q=1):
    Quaternion.normSq (position R t q)=radius R t^2:=by
  rw [position,Quaternion.normSq_smul,Quaternion.normSq_star,hq,mul_one]
theorem actual_Weyl {R:ℝ}(hr:R≠0)(t u:ℝ)(q v:ℍ[ℝ])(hq:Quaternion.normSq q=1)
    (hv:(v*star q).re=0):
    Quaternion.normSq (tangent R t u q v)=(radius R t/R)^2*(u^2+R^2*Quaternion.normSq v):=by
  have H:(star q*v).re=0:=by
    rw [Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] at *
    linarith only [hv]
  unfold tangent
  rw [Quaternion.normSq_add,Quaternion.normSq_smul,Quaternion.normSq_smul,Quaternion.normSq_star,Quaternion.normSq_star,hq]
  rw [Quaternion.star_smul,star_star,smul_mul_assoc,mul_smul_comm,smul_smul,Quaternion.re_smul,H]
  field_simp [hr] <;>ring
theorem radius_fraction {R:ℝ}(hr:R≠0)(t0 t:ℝ):
    kink R t0 t=radius R t^2/(radius R t^2+radius R t0^2):=by
  unfold kink radius
  rw [show -2*(t-t0)/R=(2:ℝ)*(t0/R)-2*(t/R) by ring,Real.exp_sub]
  have H(x:ℝ):Real.exp (2*x)=Real.exp x^2:=by
    simpa using Real.exp_natCast_mul 2 x
  rw [H,H]
  field_simp [show Real.exp (t/R)≠0 by positivity,show Real.exp (t/R)^2+Real.exp (t0/R)^2≠0 by positivity] <;>ring
#print axioms actual_tangent
#print axioms actual_Weyl
#print axioms radius_fraction
end AdS5CFT4.Gauge.CylinderSphaleron.Weyl

import AdS5CFT4.Moduli.D3MultiThroatScales
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Classical causal projection of the original D3 warped metric.
The full transverse motion enters the sign of the actual metric; an
arbitrary future-directed C¹ causal curve (not necessarily a geodesic)
cannot shorten Minkowski endpoint time by going into the six transverse
dimensions. A lower bound on H yields a stronger quantitative delay.
No boundary operator commutator or quantum causal theorem is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Causal
open Real Filter Set MeasureTheory
open scoped Topology BigOperators

def fourVelocity(dt:ℝ)(du:D3Parallel):FourTangent:=Fin.cons dt (fun i=>du i)

theorem minkowski_velocity (dt:ℝ)(du:D3Parallel):
    minkowski4 (fourVelocity dt du) (fourVelocity dt du)=‖du‖^2-dt^2:=by
  rw [minkowski4,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp [fourVelocity,Fin.succ_ne_zero,pow_two]
  ring

theorem causal_metric_equiv {H:ℝ}(Hp:0<H)(dt:ℝ)(du:D3Parallel)(dy:D3Transverse):
    d3MetricPair H (fourVelocity dt du) (fourVelocity dt du) dy dy≤0 ↔
      ‖du‖^2+H*‖dy‖^2≤dt^2:=by
  have hS:0<Real.sqrt H:=Real.sqrt_pos.2 Hp
  have E:Real.sqrt H*d3MetricPair H (fourVelocity dt du) (fourVelocity dt du) dy dy=
      ‖du‖^2+H*‖dy‖^2-dt^2:=by
    rw [d3MetricPair,minkowski_velocity,real_inner_self_eq_norm_sq,mul_add,
      ←mul_assoc,mul_inv_cancel₀ hS.ne',one_mul,←mul_assoc,←pow_two,Real.sq_sqrt Hp.le]
    ring
  rw [←mul_le_mul_iff_of_pos_left hS,E,mul_zero]
  constructor <;> intro Hh <;> linarith

abbrev Combined:=WithLp 2 (D3Parallel×D3Transverse)
def pack(s:ℝ)(u:D3Parallel)(y:D3Transverse):Combined:=WithLp.toLp 2 (u,s • y)

theorem pack_norm (s:ℝ)(u:D3Parallel)(y:D3Transverse):
    ‖pack s u y‖^2=‖u‖^2+s^2*‖y‖^2:=by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖u‖^2+‖s • y‖^2=_
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem pack_sub (s:ℝ)(u u':D3Parallel)(y y':D3Transverse):
    pack s u y-pack s u' y'=pack s (u-u') (y-y'):=by
  unfold pack
  rw [smul_sub]
  rfl

theorem future_point_bound {H h:ℝ}(Hp:0<H)(hp:0≤h)(hl:h≤H)
    (dt:ℝ)(dtp:0≤dt)(du:D3Parallel)(dy:D3Transverse)
    (causal:d3MetricPair H (fourVelocity dt du) (fourVelocity dt du) dy dy≤0):
    ‖pack (Real.sqrt h) du dy‖≤dt:=by
  have E:‖du‖^2+H*‖dy‖^2≤dt^2:=(causal_metric_equiv Hp dt du dy).mp causal
  have J:‖pack (Real.sqrt h) du dy‖^2≤dt^2:=by
    rw [pack_norm,Real.sq_sqrt hp]
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖dy‖)]
  exact le_of_sq_le_sq J dtp

def packCLM: (D3Parallel×D3Transverse) →L[ℝ] Combined:=
    (WithLp.prodContinuousLinearEquiv 2 ℝ D3Parallel D3Transverse).symm.toContinuousLinearMap

theorem pack_derivative {x:ℝ}(s:ℝ)(u:ℝ→D3Parallel)(y:ℝ→D3Transverse)
    {du:D3Parallel}{dy:D3Transverse}
    (hu:HasDerivAt u du x)(hy:HasDerivAt y dy x):
    HasDerivAt (fun t=>pack s (u t) (y t)) (pack s du dy) x:=by
  exact packCLM.hasFDerivAt.comp_hasDerivAt x (hu.prodMk (hy.const_smul s))

theorem pack_continuousOn {S:Set ℝ}(s:ℝ)(u:ℝ→D3Parallel)(y:ℝ→D3Transverse)
    (hu:ContinuousOn u S)(hy:ContinuousOn y S):
    ContinuousOn (fun t=>pack s (u t) (y t)) S:=by
  have hs:ContinuousOn (fun t:ℝ=>s • y t) S:= (continuousOn_const:ContinuousOn (fun _:ℝ=>s) S).smul hy
  have H:ContinuousOn (fun t:ℝ=>(u t,s • y t)) S:=hu.prodMk hs
  exact packCLM.continuous.comp_continuousOn H

/-- The quantitative combined endpoint distance for actual C¹ curves.
The warp can vary along the path in any manner; only the stated
pointwise lower bound, positivity and future causality are used. -/
theorem causal_endpoint_delay {a b h:ℝ}(ab:a≤b)(hp:0≤h)
    (H t:ℝ→ℝ)(u:ℝ→D3Parallel)(y:ℝ→D3Transverse)
    (dt:ℝ→ℝ)(du:ℝ→D3Parallel)(dy:ℝ→D3Transverse)
    (ct:ContinuousOn t (Icc a b))(cu:ContinuousOn u (Icc a b))(cy:ContinuousOn y (Icc a b))
    (cdt:ContinuousOn dt (Icc a b))(cdu:ContinuousOn du (Icc a b))(cdy:ContinuousOn dy (Icc a b))
    (jt:∀s∈Ioo a b,HasDerivAt t (dt s) s)(ju:∀s∈Ioo a b,HasDerivAt u (du s) s)
    (jy:∀s∈Ioo a b,HasDerivAt y (dy s) s)
    (reg:∀s∈Icc a b,0<H s ∧ h≤H s ∧ 0≤dt s ∧
      d3MetricPair (H s) (fourVelocity (dt s) (du s)) (fourVelocity (dt s) (du s)) (dy s) (dy s)≤0):
    ‖pack (Real.sqrt h) (u b-u a) (y b-y a)‖≤t b-t a:=by
  let F(s:ℝ):Combined:=pack (Real.sqrt h) (u s) (y s)
  let dF(s:ℝ):Combined:=pack (Real.sqrt h) (du s) (dy s)
  have Fct:ContinuousOn F (Icc a b):=pack_continuousOn _ _ _ cu cy
  have Dct:ContinuousOn dF (Icc a b):=pack_continuousOn _ _ _ cdu cdy
  have di:IntervalIntegrable dF volume a b:=(by rwa [uIcc_of_le ab] :ContinuousOn dF (uIcc a b)).intervalIntegrable
  have ti:IntervalIntegrable dt volume a b:=(by rwa [uIcc_of_le ab] :ContinuousOn dt (uIcc a b)).intervalIntegrable
  have jF:∀s∈Ioo a b,HasDerivAt F (dF s) s:=fun s hs=>pack_derivative _ _ _ (ju s hs) (jy s hs)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab Fct jF di
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab ct jt ti
  have B:∀s∈Icc a b,‖dF s‖≤dt s:=by
    intro s hs;obtain ⟨Hp,hl,tp,g⟩:=reg s hs
    exact future_point_bound Hp hp hl _ tp _ _ g
  rw [←pack_sub]
  change ‖F b-F a‖≤t b-t a
  rw [←E,←T]
  exact (intervalIntegral.norm_integral_le_integral_norm ab).trans
    (intervalIntegral.integral_mono_on ab di.norm ti B)

theorem endpoint_spacetime_interval {a b h:ℝ}(ab:a≤b)(hp:0≤h)
    (u:ℝ→D3Parallel)(y:ℝ→D3Transverse)(t:ℝ→ℝ)
    (bound:‖pack (Real.sqrt h) (u b-u a) (y b-y a)‖≤t b-t a):
    ‖u b-u a‖^2+h*‖y b-y a‖^2≤(t b-t a)^2:=by
  have J:=pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [pack_norm,Real.sq_sqrt hp] at J
  exact J

#print axioms causal_metric_equiv
#print axioms causal_endpoint_delay
#print axioms endpoint_spacetime_interval
end AdS5CFT4.Moduli.Causal

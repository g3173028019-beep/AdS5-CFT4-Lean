import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! The actual angular integral occurring in the six-dimensional
Green kernel smeared over a two-dimensional D3 disk. Derive the
elementary resolvent from a half-angle primitive, including BOTH
open endpoint limits. No distributional identity assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk
open Real Set Filter MeasureTheory
open scoped Topology Interval
def den(A B t:ℝ):ℝ:=A-B*cos t
def halfDen(p q t:ℝ):ℝ:=p^2*cos (t/2)^2+q^2*sin (t/2)^2
def prim(p q t:ℝ):ℝ:=2/(p*q)*arctan (q/p*tan (t/2))
theorem halfDen_pos {p q:ℝ}(pp:0<p)(qp:0<q)(t:ℝ):0<halfDen p q t:=by
  unfold halfDen
  have e:=cos_sq_add_sin_sq (t/2)
  by_cases h:cos (t/2)=0
  · have e2:sin (t/2)^2=1:=by rw [h] at e;nlinarith
    rw [h,e2];positivity
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos pp) (sq_pos_of_ne_zero h)) (by positivity)
theorem prim_jet {p q t:ℝ}(pp:0<p)(qp:0<q)(ht:t∈Ioo (-π) π):
    HasDerivAt (prim p q) (1/halfDen p q t) t:=by
  have c:0<cos (t/2):=cos_pos_of_mem_Ioo ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have d:=((hasDerivAt_tan c.ne').comp t ((hasDerivAt_id t).div_const 2)).const_mul (q/p)
  apply (d.arctan.const_mul (2/(p*q))).congr_deriv
  unfold halfDen
  simp only [Function.comp_apply,id_eq]
  have nz:0<1+(q/p*(sin (t/2)/cos (t/2)))^2:=by positivity
  rw [Real.tan_eq_sin_div_cos]
  field_simp [pp.ne',qp.ne',c.ne',(halfDen_pos pp qp t).ne',nz.ne'] <;>ring
theorem half_angle_left:Tendsto (fun t:ℝ=>t/2) (𝓝[>] (-π)) (𝓝[>] (-(π/2))):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have c:Continuous (fun t:ℝ=>t/2):=continuous_id.div_const 2
    have h:=c.continuousAt (x:=-π).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (-π)))
    convert h using 1 <;>simp [neg_div]
  · filter_upwards [self_mem_nhdsWithin] with t (h:-π<t)
    change -(π/2)<t/2;linarith
theorem half_angle_right:Tendsto (fun t:ℝ=>t/2) (𝓝[<] π) (𝓝[<] (π/2)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (h:t<π)
    change t/2<π/2;linarith
theorem prim_left {p q:ℝ}(pp:0<p)(qp:0<q):
    Tendsto (prim p q) (𝓝[>] (-π)) (𝓝 (-π/(p*q))):=by
  have h:=tendsto_tan_neg_pi_div_two.comp half_angle_left
  have k:0<q/p:=by positivity
  have s:= (tendsto_const_mul_atBot_of_pos k).mpr h
  have a:=(tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp s
  have e:=a.const_mul (2/(p*q))
  convert e using 2 <;>simp [prim,Function.comp_def] <;>ring
theorem prim_right {p q:ℝ}(pp:0<p)(qp:0<q):
    Tendsto (prim p q) (𝓝[<] π) (𝓝 (π/(p*q))):=by
  have h:=tendsto_tan_pi_div_two.comp half_angle_right
  have k:0<q/p:=by positivity
  have s:= (tendsto_const_mul_atTop_of_pos k).mpr h
  have a:=(tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp s
  have e:=a.const_mul (2/(p*q))
  convert e using 2 <;>simp [prim,Function.comp_def] <;>ring
theorem true_half_integral {p q:ℝ}(pp:0<p)(qp:0<q):
    (∫t in -π..π,1/halfDen p q t)=2*π/(p*q):=by
  have d:Continuous (halfDen p q):=by unfold halfDen;fun_prop
  have c:Continuous (fun t=>1/halfDen p q t):=continuous_const.div d (fun t=>(halfDen_pos pp qp t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith [pi_pos])
    (fun t ht=>prim_jet pp qp ht) (c.intervalIntegrable _ _) (prim_left pp qp) (prim_right pp qp)]
  ring
theorem den_pos {A B:ℝ}(Bp:0≤B)(AB:B<A)(t:ℝ):0<den A B t:=by
  unfold den
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one t) Bp]
theorem angular_resolvent {A B:ℝ}(Bp:0≤B)(AB:B<A):
    (∫t in -π..π,1/den A B t)=2*π/sqrt (A^2-B^2):=by
  let p:=sqrt (A-B)
  let q:=sqrt (A+B)
  have pp:0<p:=by unfold p;positivity [sub_pos.mpr AB]
  have qp:0<q:=by unfold q;positivity [lt_of_le_of_lt Bp AB]
  have p2:p^2=A-B:=sq_sqrt (by linarith)
  have q2:q^2=A+B:=sq_sqrt (by linarith)
  have eq(t:ℝ):den A B t=halfDen p q t:=by
    unfold halfDen den;rw [p2,q2]
    have c:cos t=2*cos (t/2)^2-1:=by
      calc cos t=cos (2*(t/2)):=by congr 1;ring
        _=_:=cos_two_mul _
    rw [c];linear_combination -(A+B)*cos_sq_add_sin_sq (t/2)
  simp_rw [eq]
  rw [true_half_integral pp qp]
  have d:sqrt (A^2-B^2)=p*q:=by unfold p q;rw [←sqrt_mul (show 0≤A-B by linarith)];congr 1;ring
  rw [d]
#print axioms prim_jet
#print axioms angular_resolvent
end AdS5CFT4.Moduli.RGWall.Disk

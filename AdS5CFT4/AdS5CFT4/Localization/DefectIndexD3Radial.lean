import Mathlib
/-! # Independent rotating supersymmetric black-hole D3 radial integral
Use the independently specified DBI+WZ pullback density of
2306.05463 Eq.2.26, with unequal real rotations, real nonextremal
horizon radius, complex temperature/gauge parameters. The respective
asymptotic induced time and azimuth coefficients match precisely at
the supplied cutoff relation of Eqs.2.30-2.32. We integrate the
literal finite radial density and prove the true subtraction limit.
This is not a rederivation of the ten-dimensional rotating solution.
-/
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexD3Radial
def cutoffSq(a R:ℝ):ℝ:=(R^2+a^2)/(1-a^2)
theorem cutoff_match {a:ℝ}(A:a^2≠1)(R:ℝ):
    1+cutoffSq a R=(1+R^2)/(1-a^2):=by unfold cutoffSq;field_simp [sub_ne_zero.mpr A.symm] <;>ring
def first(a r:ℝ):ℝ:=r/(1-a^2)
def second(b r:ℝ):ℝ:=r/(r^2+b^2)^2
def k(a b:ℝ)(q α:ℂ):ℂ:=q*(3*(b:ℂ)+2*(a:ℂ)*α)/(3*(1-(a:ℂ)^2))
def density(a b:ℝ)(q α:ℂ)(r:ℝ):ℂ:=(first a r:ℂ)+k a b q α*(second b r:ℂ)
def action(N:ℕ)(a b h R:ℝ)(q α β:ℂ):ℂ:=
  2*(N:ℂ)*β*(∫r in h..R,density a b q α r)-(N:ℂ)*β*(cutoffSq a R:ℂ)
def renExpr(a b h2 q α β:ℂ)(N:ℕ):ℂ:=
  -(N:ℂ)*β/(1-a^2)*((a^2+h2)-q*(3*b+2*a*α)/(3*(h2+b^2)))
theorem second_integral(b:ℝ){h R:ℝ}(P:0 < h)(H:h ≤ R):
    (∫r in h..R,second b r)=1/(2*(h^2+b^2))-1/(2*(R^2+b^2)):=by
  have posr:∀r∈uIcc h R,0 < r:=by intro r rH;rw [uIcc_of_le H] at rH;exact P.trans_le rH.1
  have D:∀r∈uIcc h R,HasDerivAt (fun t:ℝ ↦ -(1:ℝ)/(2*(t^2+b^2))) (second b r) r:=by
    intro r X
    have Pos:=posr r X
    have Q:0 < r^2+b^2:=by positivity
    have K:HasDerivAt (fun t:ℝ ↦2*(t^2+b^2)) (4*r) r:=by
      convert (((hasDerivAt_id r).pow 2).add_const (b^2)).const_mul 2 using 1 <;>simp [Pi.pow_apply,id_eq] <;>ring
    convert (hasDerivAt_const r (-1:ℝ)).fun_div K (by positivity) using 1
    unfold second;field_simp [Q.ne'] <;>ring
  have C:ContinuousOn (second b) (uIcc h R):=by
    unfold second
    apply continuousOn_id.div ((((continuous_id.pow 2).add continuous_const).pow 2).continuousOn)
    intro r X;have K:=posr r X;change (r^2+b^2)^2≠0;positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable]
  ring
theorem finite(N:ℕ){a b h R:ℝ}(A:a^2≠1)(P:0 < h)(H:h ≤ R)(q α β:ℂ):
    action N a b h R q α β=renExpr a b (h^2) q α β N-
       (N:ℂ)*β*k a b q α/((R^2+b^2:ℝ):ℂ):=by
  have A':1-a^2≠0:=sub_ne_zero.mpr A.symm
  have Ac:1-(a:ℂ)^2≠0:=by exact_mod_cast A'
  have H0:((h^2+b^2:ℝ):ℂ)≠0:=by exact_mod_cast (show h^2+b^2≠0 by positivity)
  have R0:((R^2+b^2:ℝ):ℂ)≠0:=by have K:=P.trans_le H;exact_mod_cast (show R^2+b^2≠0 by positivity)
  have C:Continuous (first a):=by unfold first;fun_prop
  have D:ContinuousOn (second b) (uIcc h R):=by
    unfold second;apply continuousOn_id.div ((((continuous_id.pow 2).add continuous_const).pow 2).continuousOn)
    intro r HR;rw [uIcc_of_le H] at HR;have K:=P.trans_le HR.1;change (r^2+b^2)^2≠0;positivity
  have J:(∫r in h..R,(first a r:ℂ))=((R^2-h^2:ℝ):ℂ)/(2*(1-(a:ℂ)^2)):=by
    rw [intervalIntegral.integral_ofReal]
    have E:(∫r in h..R,first a r)=(R^2-h^2)/(2*(1-a^2)):=by
      unfold first;simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const,integral_id];field_simp [A'] <;>ring
    rw [E];push_cast;ring
  have K:(∫r in h..R,(second b r:ℂ))=((1/(2*(h^2+b^2))-1/(2*(R^2+b^2)):ℝ):ℂ):=by
    rw [intervalIntegral.integral_ofReal,second_integral b P H]
  have U:IntervalIntegrable (fun r ↦(first a r:ℂ)) volume h R:=
    (Complex.continuous_ofReal.comp C).intervalIntegrable _ _
  have V:IntervalIntegrable (fun r ↦(second b r:ℂ)) volume h R:=
    (Complex.continuous_ofReal.comp_continuousOn D).intervalIntegrable
  unfold action density
  rw [intervalIntegral.integral_add U (V.const_mul _),intervalIntegral.integral_const_mul,J,K]
  unfold renExpr cutoffSq k
  push_cast at *
  field_simp [Ac,H0,R0] <;>ring
theorem renormalized(N:ℕ){a b h:ℝ}(A:a^2≠1)(P:0 < h)(q α β:ℂ):
    Tendsto (fun R:ℝ ↦action N a b h R q α β) atTop (𝓝 (renExpr a b (h^2) q α β N)):=by
  have T:Tendsto (fun R:ℝ ↦ R^2+b^2) atTop atTop:=tendsto_atTop_add_const_right _ (b^2) (tendsto_pow_atTop (by decide : 2≠0))
  have U: Tendsto (fun R:ℝ ↦ ((R^2+b^2:ℝ)⁻¹:ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp T)
  have V:=((U.const_mul ((N:ℂ)*β*k a b q α)).const_sub (renExpr a b (h^2) q α β N))
  simp only [mul_zero,sub_zero] at V
  apply V.congr'
  filter_upwards [eventually_ge_atTop h] with R R0
  rw [finite N A P R0]
  push_cast;ring
#print axioms cutoff_match
#print axioms finite
#print axioms renormalized
end AdS5CFT4.Localization.DefectIndexD3Radial

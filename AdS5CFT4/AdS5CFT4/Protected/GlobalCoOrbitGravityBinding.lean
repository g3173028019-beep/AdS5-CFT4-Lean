import AdS5CFT4.Protected.GlobalCoOrbitBoost
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoOrbit
open Real Filter
open scoped Topology
/-- q=r², actual stationary timelike point-particle energy in the
linear Schwarzschild-AdS5 perturbation at fixed orbital J. -/
def probe(μ m q J:ℝ):ℝ:=sqrt ((1+q-μ/q)*(m^2+J^2/q))
theorem actual_minimum{m q J:ℝ}(hm:0<m)(hq:0<q)(hJ:0≤J):m+J≤probe 0 m q J:=by
 have S:((1+q)*(m^2+J^2/q))-(m+J)^2=(m*q-J)^2/q:=by field_simp [hq.ne'] <;>ring
 have P:0≤(1+q)*(m^2+J^2/q):=by positivity
 unfold probe;simp only [zero_div,sub_zero]
 apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
 rw [sq_sqrt P];linarith [show 0≤(m*q-J)^2/q by positivity]
lemma orbit_zero{m q:ℝ}(hm:0<m)(hq:0<q):probe 0 m q (m*q)=m*(1+q):=by
 have S:(1+q-0/q)*(m^2+(m*q)^2/q)=(m*(1+q))^2:=by field_simp [hq.ne'] <;>ring
 rw [probe,S,sqrt_sq (by positivity)]
theorem actual_jet{m q:ℝ}(hm:0<m)(hq:0<q):HasDerivAt (fun μ=>probe μ m q (m*q)) (-m/(2*q)) 0:=by
 have D:HasDerivAt (fun μ:ℝ=>(1+q-μ/q)*(m^2+(m*q)^2/q)) (-(m^2+(m*q)^2/q)/q) 0:=by
  convert (((hasDerivAt_id (0:ℝ)).div_const q).const_sub (1+q)).mul_const (m^2+(m*q)^2/q) using 1 <;> first | rfl | ring
 have P:0<(1+q-0/q)*(m^2+(m*q)^2/q):=by simp;positivity
 apply (D.sqrt P.ne').congr_deriv
 change (-(m^2+(m*q)^2/q)/q)/(2*probe 0 m q (m*q))= -m/(2*q)
 rw [orbit_zero hm hq];field_simp [hq.ne',hm.ne',show 1+q≠0 by positivity] <;>ring
def orbitalBinding(m n N l:ℝ):ℝ:= -2*m^2*n^2/(3*N^2*l*(l+m+n))
theorem measured_pair{m n N:ℝ}(hm:0<m)(hn:0<n)(hN:0<N)(a b:ℝ)
 (com:m*sinh (2*a)=n*sinh (2*b))(h:0<spin m n a b):
 (4*m/(3*N^2))*deriv (fun μ=>probe μ n (sinh (a+b)^2) (n*sinh (a+b)^2)) 0=
 orbitalBinding m n N (spin m n a b):=by
 have R:=relative_radius hm hn a b com
 have Q:0<sinh (a+b)^2:=by rw [R];positivity
 rw [(actual_jet hn Q).deriv,R,orbitalBinding]
 field_simp [hm.ne',hn.ne',hN.ne',h.ne',show spin m n a b+m+n≠0 by positivity] <;>ring
lemma rational_limit(A B:ℝ):Tendsto (fun l:ℝ=>l^2/((l+A)*(l+B))) atTop (𝓝 1):=by
 have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
 have D:=((I.const_mul A).const_add 1).mul ((I.const_mul B).const_add 1)
 simp only [mul_zero,add_zero,one_mul] at D
 have H:=D.inv₀ one_ne_zero
 simp only [inv_one] at H
 apply H.congr'
 filter_upwards [eventually_gt_atTop (max 0 (max (-A) (-B)))] with l L
 have P:0<l:=lt_of_le_of_lt (le_max_left _ _) L
 have Q:0<l+A:=by linarith [lt_of_le_of_lt ((le_max_left (-A) (-B)).trans (le_max_right (0:ℝ) _)) L]
 have W:0<l+B:=by linarith [lt_of_le_of_lt ((le_max_right (-A) (-B)).trans (le_max_right (0:ℝ) _)) L]
 field_simp [P.ne',Q.ne',W.ne'] <;>ring
theorem gravity_high_spin(m n N:ℝ)(hN:0<N):Tendsto (fun l=>l^2*orbitalBinding m n N l) atTop (𝓝 (-2*m^2*n^2/(3*N^2))):=by
 have H:=(rational_limit 0 (m+n)).const_mul (-2*m^2*n^2/(3*N^2))
 simp only [mul_one] at H
 apply H.congr';filter_upwards [eventually_gt_atTop (max 0 (-(m+n)))] with l L
 have P:0<l:=lt_of_le_of_lt (le_max_left _ _) L
 have Q:0<l+m+n:=by linarith [lt_of_le_of_lt (le_max_right (0:ℝ) (-(m+n))) L]
 unfold orbitalBinding;field_simp [P.ne',Q.ne',hN.ne',show m+n+l≠0 by linarith,show l+(m+n)≠0 by linarith] <;>ring
#print axioms actual_minimum
#print axioms actual_jet
#print axioms measured_pair
#print axioms gravity_high_spin
end AdS5CFT4.Protected.GlobalCoOrbit

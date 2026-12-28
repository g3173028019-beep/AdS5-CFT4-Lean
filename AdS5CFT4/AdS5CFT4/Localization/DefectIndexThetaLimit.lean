import AdS5CFT4.Localization.DefectIndexTheta
import Mathlib.Analysis.Normed.Ring.InfiniteProd
/-! # Actual product limit with summable domination -/
open Complex Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexTheta
def tail(q z:ℂ):ℂ:=∏' n:ℕ,(1-z*q^(n+1))
theorem tail_split {q:ℂ}(Q:‖q‖ < 1)(z:ℂ):poch q z=(1-z)*tail q z:=by
  rw [split Q]
  unfold poch tail
  simp only [pow_succ',←mul_assoc]
theorem tail_limit {α:Type*}{l:Filter α}{q z:α→ℂ}{c:ℂ}
    (Q:Tendsto q l (𝓝 0))(Z:Tendsto z l (𝓝 c)):
    Tendsto (fun a ↦tail (q a) (z a)) l (𝓝 1):=by
  let b:ℕ→ℝ:=fun n ↦(‖c‖+1)*(1/2:ℝ)^(n+1)
  let f:α→ℕ→ℂ:=fun a n ↦ -(z a*(q a)^(n+1))
  have S:Summable b:=((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))).mul_left _
  have P:∀k:ℕ,Tendsto (fun a ↦f a k) l (𝓝 (0:ℂ)):=by
    intro k
    simpa [f] using (Z.mul (Q.pow (k+1))).neg
  have D:∀ᶠ a in l,∀k:ℕ,‖f a k‖ ≤ b k:=by
    have B:∀ᶠ a in l,‖q a‖ < 1/2:=Q.norm.eventually (Iio_mem_nhds (by norm_num))
    have C:∀ᶠ a in l,‖z a‖ < ‖c‖+1:=Z.norm.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [B,C] with a d e k
    simp only [f,b,norm_neg,norm_mul,norm_pow]
    gcongr
  have T:=tendsto_tprod_one_add_of_dominated_convergence (g:=fun _ :ℕ ↦(0:ℂ)) (f:=f) S P D
  simpa only [tail,f,←sub_eq_add_neg,add_zero,tprod_one] using T
theorem poch_limit {α:Type*}{l:Filter α}{q z:α→ℂ}{c:ℂ}
    (Q:Tendsto q l (𝓝 0))(Z:Tendsto z l (𝓝 c)):
    Tendsto (fun a ↦poch (q a) (z a)) l (𝓝 (1-c)):=by
  have X:=((tendsto_const_nhds (x:=(1:ℂ))).sub Z).mul (tail_limit Q Z)
  simp only [mul_one] at X
  apply X.congr'
  have B:∀ᶠ a in l,‖q a‖ < 1:=Q.norm.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [B] with a h
  exact (tail_split h (z a)).symm
theorem theta_limit {α:Type*}{l:Filter α}{q z:α→ℂ}{c d:ℂ}
    (Q:Tendsto q l (𝓝 0))(Z:Tendsto z l (𝓝 c))
    (W:Tendsto (fun a ↦q a/z a) l (𝓝 d)):
    Tendsto (fun a ↦theta (q a) (z a)) l (𝓝 ((1-c)*(1-d))):=by
  exact (poch_limit Q Z).mul (poch_limit Q W)
#print axioms tail_limit
#print axioms theta_limit
end AdS5CFT4.Localization.DefectIndexTheta

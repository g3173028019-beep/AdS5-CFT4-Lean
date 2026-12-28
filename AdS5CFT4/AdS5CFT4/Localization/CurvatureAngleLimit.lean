import AdS5CFT4.Localization.CurvatureAngleMesh
/-! The genuine two-loop Fourier/polylog expression and its
φ→0⁺ limiting curvature coefficient. The Riemann estimate is
uniform and no divergent harmonic derivative is exchanged. -/
noncomputable section
open Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureAngle
open AdS5CFT4.Localization.MovingBarnes (reciprocal)

def term(h:ℝ)(n:ℕ):ℝ:=(1-cos (2*h*(n+1)))/(n+1:ℝ)^3-h*sin (2*h*(n+1))/(n+1:ℝ)^2
def twoLoop(h:ℝ):ℝ:=4*∑'n:ℕ,term h n

lemma term_sum(h:ℝ):Summable (term h):=by
  have P(p:ℕ)(P:1<p):Summable (fun n:ℕ=>1/(n+1:ℝ)^p):=by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr P)
  apply Summable.of_norm_bounded ((P 3 (by decide)).mul_left 2 |>.add ((P 2 (by decide)).mul_left |h|))
  intro n
  have N:0<(n+1:ℝ):=by positivity
  have A:|1-cos (2*h*(n+1))|≤2:=by
    apply (abs_sub _ _).trans
    rw [abs_one]
    linarith only [abs_cos_le_one (2*h*(n+1))]
  unfold term
  rw [Real.norm_eq_abs]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div,abs_mul,abs_of_pos (pow_pos N 3),abs_of_pos (pow_pos N 2)]
  calc
    _≤2/(n+1:ℝ)^3+|h| * 1/(n+1:ℝ)^2:=add_le_add
      (div_le_div_of_nonneg_right A (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)) (by positivity))
    _=_:=by ring

lemma mesh_term {h:ℝ}(H:0<h)(n:ℕ):
    h*shape (h*(n+1))=term h n/h^2:=by
  unfold shape term
  rw [show 2*(h*((n:ℝ)+1))=2*h*(n+1) by ring]
  field_simp [H.ne',show (n+1:ℝ)≠0 by positivity]

theorem true_mesh_error(h:ℝ)(H:0<h):|(∑'n:ℕ,h*shape (h*(n+1)))-1|≤320*h*(1+h):=by
  have S:Summable (fun n:ℕ=>h*shape (h*(n+1))):=by
    simp_rw [mesh_term H]
    exact (term_sum h).div_const _
  have A:Tendsto (fun m:ℕ=>h*m) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop H
  have B:=primitive_tail.comp A
  have C:Tendsto (reciprocal h) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 A)
  have L:=(S.hasSum.tendsto_sum_nat.sub (B.sub_const (primitive 0))).abs
  have R:=((tendsto_const_nhds (x:=(1:ℝ))).sub C).const_mul (320*h*(1+h))
  rw [primitive_zero] at L
  norm_num only [sub_neg_eq_add,zero_add,sub_zero,mul_one] at L R
  apply le_of_tendsto_of_tendsto' L R
  simpa [primitive_zero,Function.comp_def] using finite_error h H

theorem true_two_loop_error(h:ℝ)(H:0<h):|twoLoop h/h^2-4|≤1280*h*(1+h):=by
  have E:=true_mesh_error h H
  simp_rw [mesh_term H] at E
  rw [tsum_div_const] at E
  unfold twoLoop
  rw [show 4*(∑'n:ℕ,term h n)/h^2-4=4*((∑'n:ℕ,term h n)/h^2-1) by ring,abs_mul,abs_of_pos (by norm_num : 0<(4:ℝ))]
  calc
    _≤4*(320*h*(1+h)):=mul_le_mul_of_nonneg_left E (by norm_num)
    _=_:=by ring

theorem actual_two_loop_curvature:
    Tendsto (fun h:ℝ=>twoLoop h/h^2) (𝓝[>] (0:ℝ)) (𝓝 4):=by
  have H:Tendsto (fun h:ℝ=>h) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have R: Tendsto (fun h:ℝ=>1280*h*(1+h)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (H.const_mul (1280:ℝ)).mul (H.const_add 1)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ R
  filter_upwards [self_mem_nhdsWithin] with h Hh
  rw [Real.dist_eq]
  exact true_two_loop_error h Hh

#print axioms true_two_loop_error
#print axioms actual_two_loop_curvature
end AdS5CFT4.Localization.CurvatureAngle

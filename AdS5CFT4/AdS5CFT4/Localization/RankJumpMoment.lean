import AdS5CFT4.Localization.RankJumpNahm
/-! # Finite rank-jump Cartan quadratic moment
The classical rank-k block is evaluated before the large-k limit,
including the exact k³−k correction. -/
open Matrix Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.RankJumpMoment
open RankJumpNahm
theorem first (n:ℕ):∑i∈range n,(i:ℝ)=(n:ℝ)*((n:ℝ)-1)/2:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [sum_range_succ,ih];push_cast;ring
theorem second (n:ℕ):∑i∈range n,(i:ℝ)^2=(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [sum_range_succ,ih];push_cast;ring
theorem centered (n:ℕ):∑i:Fin n,(t n i)^2=(n:ℝ)*((n:ℝ)^2-1)/12:=by
  unfold t;rw [Fin.sum_univ_eq_sum_range (fun i:ℕ↦(((n:ℝ)-1)/2-(i:ℝ))^2)]
  have X(i:ℕ):(((n:ℝ)-1)/2-(i:ℝ))^2=(((n:ℝ)-1)/2)^2-((n:ℝ)-1)*i+(i:ℝ)^2:=by ring
  simp_rw [X,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,first,second]
  ring
theorem color (k:ℕ):((X k)*(X k)+(Y k)*(Y k)+(Z k)*(Z k)).trace=
      (3:ℂ)*(∑i:Fin k,(t k i)^2:ℝ):=by
  rw [casimir,Matrix.trace_smul,Matrix.trace_one,centered]
  simp [Fintype.card_fin];push_cast;ring
theorem actual (k:ℕ)(z:ℝ):((phi (Z k) z)^2).trace=((k:ℂ)*((k:ℂ)^2-1))/((12:ℂ)*(z:ℂ)^2):=by
  rw [cartan_moments]
  simp_rw [mul_pow,←Finset.mul_sum,←Complex.ofReal_pow,←Complex.ofReal_sum,centered];push_cast
  by_cases H:z=0
  · simp [H]
  · field_simp [show (z:ℂ)≠0 by exact_mod_cast H] <;>ring
theorem planar:Tendsto (fun n:ℕ ↦(∑i:Fin n,(t n i)^2)/(n:ℝ)^3) atTop (𝓝 (1/12)):=by
  have L:Tendsto (fun n:ℕ ↦(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have R:Tendsto (fun n:ℕ ↦(1-((n:ℝ)⁻¹)^2)/12) atTop (𝓝 (1/12)):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (L.pow 2) |>.div_const 12
  apply R.congr';filter_upwards [eventually_ge_atTop 1] with n N
  rw [centered];field_simp [show (n:ℝ)≠0 by exact_mod_cast (show n≠0 by omega)] <;>ring
#print axioms actual
#print axioms planar
end AdS5CFT4.Localization.RankJumpMoment

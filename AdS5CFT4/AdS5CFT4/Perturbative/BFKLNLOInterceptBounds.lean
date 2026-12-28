import AdS5CFT4.Perturbative.BFKLNLOIntercept
import AdS5CFT4.Perturbative.BFKLNLOTail
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # Rigorous moderate numerical interval for the NLO intercept coefficient.
Actual finite rational paired sums and analytic infinite tail bounds,
not a fitted numerical integration or a decimal from the source.
The published c(0,1/2)≈7.5812 lies inside the resulting interval. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.NLO
open Real Filter Finset
open scoped Topology

theorem P_numerical : (9/5:ℝ)<P ∧ P<(37/20:ℝ) := by
  have E:=actual_cutoff_bounds (K:=6) (by norm_num) 6
  have L:(9/5:ℝ)<lower 6 6 := by
    norm_num [lower,pair,a,sum_range_succ]
  have U:upper 6 6+1/(6:ℝ)^2<(37/20:ℝ) := by
    norm_num [upper,pair,a,sum_range_succ]
  exact ⟨L.trans_le E.1,E.2.trans_lt U⟩

theorem zeta2_value : zeta 2=Real.pi^2/6 := by
  have E:HasSum (zTerm 2) (Real.pi^2/6) := by
    unfold zTerm
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  exact E.tsum_eq

theorem zeta2_bounds : (164/100:ℝ)<zeta 2 ∧ zeta 2<(166/100:ℝ) := by
  rw [zeta2_value]
  constructor <;>nlinarith [Real.pi_gt_d2,Real.pi_lt_d2,
    sq_nonneg (Real.pi-3.14),mul_pos (sub_pos.mpr Real.pi_gt_d2) (by positivity:0<Real.pi+3.14),
    mul_pos (sub_pos.mpr Real.pi_lt_d2) (by positivity:0<Real.pi+3.15)]

theorem cubic_tail {K : ℕ} (H : 0<K) :
    (∑' n,zTerm 3 (n+K))≤1/(2*(K:ℝ)^2) := by
  have L : Tendsto (fun n=>invLevel K n^2) atTop (𝓝 0) := by simpa using (level_lim K).pow 2
  have Q:=telescoping L (fun n=>pow_le_pow_left₀ (by unfold invLevel;positivity) (level_decrease H n) 2)
  have U (n:ℕ):zTerm 3 (n+K)≤(1/2)*(invLevel K n^2-invLevel K (n+1)^2) := by
    unfold invLevel zTerm;push_cast
    have P:0<(K:ℝ)+(n:ℝ):=by positivity
    have R:0<(K:ℝ)+(n:ℝ)+1:=by positivity
    field_simp [P.ne',R.ne']
    nlinarith [Nat.cast_nonneg (α:=ℝ) n,show 0≤(K:ℝ) by positivity]
  have S:=(zsum (by norm_num : 1<3)).comp_injective (i:=fun n:ℕ=>n+K) (fun a b e=>by dsimp at e;omega)
  have T:=S.tsum_le_tsum U (Q.mul_left (1/2)).summable
  rw [(Q.mul_left (1/2)).tsum_eq] at T
  simpa [invLevel,one_div,inv_pow,mul_assoc,mul_comm] using T

theorem zeta3_bounds : (119/100:ℝ)<zeta 3 ∧ zeta 3<(121/100:ℝ) := by
  have E:=(zsum (by norm_num : 1<3)).sum_add_tsum_nat_add 8
  have T:=cubic_tail (K:=8) (by norm_num)
  have Z:0≤∑'n,zTerm 3 (n+8):=tsum_nonneg fun n=>by unfold zTerm;positivity
  have A:(119/100:ℝ)<∑ n∈range 8,zTerm 3 n := by norm_num [zTerm,sum_range_succ]
  have B:(∑ n∈range 8,zTerm 3 n)+1/(2*(8:ℝ)^2)<(121/100:ℝ) := by norm_num [zTerm,sum_range_succ]
  unfold zeta
  rw [←E]
  constructor <;>linarith

theorem c0_value : c0=2*zeta 2+(22*zeta 3-8*P)/(4*Real.log 2) := by
  unfold c0
  rw [delta_value,chi0]
  field_simp [(Real.log_pos (by norm_num : 1<(2:ℝ))).ne'] <;>ring

theorem c0_bound : (73/10:ℝ)<c0 ∧ c0<(39/5:ℝ) := by
  rw [c0_value]
  rcases P_numerical with ⟨pL,pU⟩
  rcases zeta2_bounds with ⟨sL,sU⟩
  rcases zeta3_bounds with ⟨tL,tU⟩
  have lL:(69/100:ℝ)<Real.log 2:=by linarith [Real.log_two_gt_d9]
  have lU:Real.log 2<(70/100:ℝ):=by linarith [Real.log_two_lt_d9]
  have D:0<4*Real.log 2:=by positivity
  have N: (1138/100:ℝ)<22*zeta 3-8*P := by linarith
  have M:22*zeta 3-8*P<(1222/100:ℝ) := by linarith
  have E:(406/100:ℝ)<(22*zeta 3-8*P)/(4*Real.log 2) := (lt_div_iff₀ D).mpr (by linarith)
  have F:(22*zeta 3-8*P)/(4*Real.log 2)<(444/100:ℝ) := (div_lt_iff₀ D).mpr (by linarith)
  constructor <;>linarith

end AdS5CFT4.Perturbative.Regge.NLO
#print axioms AdS5CFT4.Perturbative.Regge.NLO.c0_bound

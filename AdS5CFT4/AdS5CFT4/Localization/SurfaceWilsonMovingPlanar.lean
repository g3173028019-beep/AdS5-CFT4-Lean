import AdS5CFT4.Localization.SurfaceWilsonPhysical
import Mathlib.Analysis.Normed.Group.Tannery

/-! A moving-rank, moving-source planar limit, for arbitrary fixed
finite number of Levi blocks whose relative ranks converge. The full
Laguerre observable is controlled uniformly by a summable exponential
envelope, not by termwise formal large-N series. -/
noncomputable section
open Filter Finset Real Complex
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceWilson

theorem moving_rank_coeff {r : ℕ → ℕ} (R : Tendsto r atTop atTop) {u : ℕ → ℝ} {v : ℝ}
    (U : Tendsto u atTop (𝓝 v)) (k : ℕ) :
    Tendsto (fun j ↦planarRankTerm (r j) k (u j)) atTop
      (𝓝 (v^k / ((k.factorial:ℝ)*(k+1).factorial))) := by
  have T := ((planarRankTerm_tendsto k 1).comp R).mul (U.pow k)
  simp only [one_pow,Function.comp_apply] at T
  convert T using 1
  · funext j;unfold planarRankTerm;ring
  · ring

theorem moving_rank_bound {n k : ℕ} (N : 0<n) {u v : ℝ} (U : 0≤u) (V : u≤v) :
    ‖planarRankTerm n k u‖ ≤ v^k/k.factorial := by
  have D : (n:ℝ)≠0:=by exact_mod_cast N.ne'
  have H : (n.choose (k+1):ℝ)*(1/(n:ℝ))^(k+1) ≤ 1 := by
    calc
      _ ≤ (n:ℝ)^(k+1)*(1/(n:ℝ))^(k+1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.choose_le_pow n (k+1)
      _ = 1 := by rw [←mul_pow];field_simp;simp
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤planarRankTerm n k u by unfold planarRankTerm;positivity),planarRankTerm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ 1*u^k := mul_le_mul_of_nonneg_right H (pow_nonneg U _)
    _ ≤ v^k := by rw [one_mul]; exact pow_le_pow_left₀ U V _

theorem moving_planar {r : ℕ → ℕ} (R : Tendsto r atTop atTop) {u : ℕ → ℝ} {v : ℝ}
    (U : Tendsto u atTop (𝓝 v)) (P : ∀j,0≤u j) (V : 0≤v) :
    Tendsto (fun j ↦wilson (r j) (Real.sqrt (u j/r j))) atTop (𝓝 (besselRatio v)) := by
  have T : Tendsto (fun j ↦∑'k,planarRankTerm (r j) k (u j)) atTop (𝓝 (besselRatio v)) := by
    apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (v+1))
      (moving_rank_coeff R U)
    filter_upwards [R (eventually_ge_atTop 1),U (Iio_mem_nhds (show v<v+1 by linarith))] with j Rj Uj
    exact fun k ↦ moving_rank_bound (show 0<r j from (show 1≤r j from Rj)) (P j) (le_of_lt Uj)
  have Z : Tendsto (fun j ↦ (u j/(r j:ℝ))/2) atTop (𝓝 0) := by
    have Q: Tendsto (fun j ↦ (1/(r j:ℝ))) atTop (𝓝 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp R
    have W: Tendsto (fun j ↦ u j*(1/(r j:ℝ))) atTop (𝓝 (v*0)):=U.mul Q
    simpa [mul_zero,div_eq_mul_inv] using W.div_const 2
  have E : Tendsto (fun j ↦ Real.exp ((u j/(r j:ℝ))/2)) atTop (𝓝 1) := by simpa [Real.exp_zero] using Z.rexp
  simpa only [one_mul,←wilson_scaled_tsum _ _ (P _)] using E.mul T

variable {ι : Type*} [Fintype ι]
def rankFraction (n : ι → ℕ) (l : ι) : ℝ := (n l:ℝ)/totalRank n

theorem fraction_nonneg (n : ι → ℕ) (l : ι) : 0≤rankFraction n l := by unfold rankFraction;positivity

/-- True finite-rank sum limit at fixed full 't Hooft coupling. Every
positive filling fraction can vary with N; no common rate of growth
of the ranks is required. Eq.(4.98) per-block Bessel factors. -/
theorem levi_planar {n : ℕ → ι → ℕ} {ν : ι → ℝ}
    (R : ∀l,Tendsto (fun j ↦ n j l) atTop atTop)
    (H : ∀l,Tendsto (fun j ↦rankFraction (n j) l) atTop (𝓝 (ν l)))
    (V : ∀l,0≤ν l) {lam A1 A2 : ℝ} (L : 0≤lam) (H1 : 0<A1) (H2 : 0<A2)
    (α β : ι → ℝ) :
    Tendsto (fun j ↦physical (n j) (lam/(totalRank (n j))) A1 A2 α β) atTop
      (𝓝 (∑l,(ν l:ℂ)*surfacePhase A1 A2 (α l) (β l) *
        (besselRatio (lam*areaFactor A1 A2*ν l):ℂ))) := by
  classical
  have P : 0≤lam*areaFactor A1 A2:=by unfold areaFactor;positivity
  have T (l : ι) : Tendsto (fun j ↦ wilson (n j l)
      (Real.sqrt (lam*areaFactor A1 A2*rankFraction (n j) l/(n j l)))) atTop
      (𝓝 (besselRatio (lam*areaFactor A1 A2*ν l))) :=
    moving_planar (R l) ((H l).const_mul _) (fun j ↦ mul_nonneg P (fraction_nonneg _ _)) (mul_nonneg P (V l))
  have E := tendsto_finsetSum univ (fun l _ ↦
    (((Complex.continuous_ofReal.tendsto _).comp (H l)).mul_const
      (surfacePhase A1 A2 (α l) (β l))).mul ((Complex.continuous_ofReal.tendsto _).comp (T l)))
  apply E.congr'
  have Q : ∀ᶠ j in atTop, ∀ l,0<n j l := by
    rw [Filter.eventually_all]
    exact fun l ↦ (R l) (eventually_gt_atTop 0)
  filter_upwards [Q] with j hj
  rw [physical_measured_wilson _ (by positivity) H1 H2]
  apply sum_congr rfl;intro l _
  simp only [Function.comp_apply,rankFraction,ofReal_div,ofReal_natCast]
  have N : (n j l:ℝ)≠0:=by exact_mod_cast (hj l).ne'
  have W : lam*areaFactor A1 A2*((n j l:ℝ)/(totalRank (n j):ℝ))/(n j l:ℝ) =
      lam/(totalRank (n j):ℝ)*areaFactor A1 A2 := by field_simp [N] <;>ring
  rw [W]

#print axioms moving_planar
#print axioms levi_planar
end AdS5CFT4.Localization.SurfaceWilson

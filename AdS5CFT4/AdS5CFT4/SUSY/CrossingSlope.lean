import AdS5CFT4.SUSY.ComplexOPEConvergence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # An actual nontrivial linear probe at the crossing-symmetric point
The crossing kernel itself vanishes at 1/2. Its first diagonal derivative,
however, has a concrete sign on the heavy long spectrum: K' ≥ (Δ/4−1)A.
This is derived from the physical long Wronskian, not an assumed positive
functional. The unaccounted scalar window Δ<4 need not obey this sign. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossSlope
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.Long2222 AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.SUSY.StressBootstrap Filter Set
open scoped Topology

def diagonal (d:ℝ) (ℓ:ℕ) (r:ℝ) := (regularAtomic d ℓ r r).re
def crossing (d:ℝ) (ℓ:ℕ) (r:ℝ) := (1-r)^4*diagonal d ℓ r-r^4*diagonal d ℓ (1-r)

theorem diagonal_analytic {d:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) {z:ℂ} (Z:InPatch z) :
    AnalyticAt ℂ (fun w↦regularAtomic d ℓ w w) z := by
  obtain ⟨h,l⟩:=lower_params bound
  have H:=seed_analytic 0 0 _ h Z;have L:=seed_analytic 0 0 _ l Z
  have e: (fun w↦regularAtomic d ℓ w w) = fun w:ℂ ↦
      w^2*(deriv (seed 0 0 (high ((d:ℂ)+4) ℓ)) w*seed 0 0 (low ((d:ℂ)+4) ℓ) w-
        deriv (seed 0 0 (low ((d:ℂ)+4) ℓ)) w*seed 0 0 (high ((d:ℂ)+4) ℓ) w)/(w*w)^2 := by
    funext w; simp only [regularAtomic,diagonal_value]
  rw [e]
  exact ((analyticAt_id.pow 2).mul ((H.deriv.mul L).sub (L.deriv.mul H))).div
    ((analyticAt_id.mul analyticAt_id).pow 2) (pow_ne_zero _ (mul_ne_zero (Complex.slitPlane_ne_zero Z.2) (Complex.slitPlane_ne_zero Z.2)))

theorem diagonal_diff {d r:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (r0:0<r) (r1:r<1) :
    DifferentiableAt ℝ (diagonal d ℓ) r :=
  ((diagonal_analytic bound (real_patch r0 r1)).differentiableAt.hasDerivAt.real_of_complex).differentiableAt

theorem slope_lower {d r:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (r0:0<r) (r1:r<1) :
    d/r*diagonal d ℓ r≤deriv (diagonal d ℓ) r := by
  have E: (fun t:ℝ ↦ diagonal d ℓ t/t^d)=ᶠ[𝓝 r] profile d ℓ := by
    filter_upwards [Ioo_mem_nhds r0 r1] with t ht
    rw [diagonal,regular_profile bound ht.1 ht.2,Complex.ofReal_re,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht.1 _).ne']
  have mono:MonotoneOn (profile d ℓ) (Ioo 0 1) := fun x hx y hy xy ↦ profile_mono bound hx.1.le xy hy.2
  have M:=mono.derivWithin_nonneg (x:=r)
  rw [derivWithin_of_isOpen isOpen_Ioo ⟨r0,r1⟩,← E.deriv_eq] at M
  have D:=diagonal_diff bound r0 r1
  have P:=Real.hasDerivAt_rpow_const (x:=r) (p:=d) (Or.inl r0.ne')
  have den:=Real.rpow_pos_of_pos r0 d
  rw [(D.hasDerivAt.fun_div P den.ne').deriv,Real.rpow_sub_one r0.ne'] at M
  have m:0≤deriv (diagonal d ℓ) r*r^d-diagonal d ℓ r*(d*(r^d/r)) :=
    by simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos den)).mp M
  apply (le_of_mul_le_mul_right (a:=r^d) _ den)
  nlinarith only [show (d/r*diagonal d ℓ r)*r^d≤deriv (diagonal d ℓ) r*r^d by
    calc
      _=diagonal d ℓ r*(d*(r^d/r)) := by ring
      _≤_ := sub_nonneg.mp m]

theorem crossing_slope {d:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) :
    crossing d ℓ (1/2)=0 ∧ deriv (crossing d ℓ) (1/2)=
      deriv (diagonal d ℓ) (1/2)/8-diagonal d ℓ (1/2) := by
  have H:=(diagonal_diff bound (r:=1/2) (by norm_num) (by norm_num)).hasDerivAt
  have T:HasDerivAt (fun t:ℝ ↦ 1-t) (-1) (1/2) := (hasDerivAt_id' (1/2:ℝ)).const_sub 1
  have J:HasDerivAt (fun t:ℝ↦diagonal d ℓ (1-t)) (deriv (diagonal d ℓ) (1/2)*(-1)) (1/2) :=
    H.comp_of_eq (1/2:ℝ) T (by norm_num)
  have Q:=((T.fun_pow 4).fun_mul H).fun_sub (((hasDerivAt_id' (1/2:ℝ)).fun_pow 4).fun_mul J)
  constructor
  · norm_num [crossing]
  · exact Q.deriv.trans (by norm_num; ring)

theorem heavy_sign (D:LongDatum) (heavy:4≤D.dimension) :
    (D.dimension/4-1)*diagonal D.dimension D.spin (1/2)≤deriv (crossing D.dimension D.spin) (1/2) ∧
      0≤deriv (crossing D.dimension D.spin) (1/2) := by
  have h:=slope_lower D.long_bound (r:=1/2) (by norm_num) (by norm_num)
  have A:0≤diagonal D.dimension D.spin (1/2) :=
    (by positivity : 0≤((D.spin+1:ℕ):ℝ)*(1/2:ℝ)^D.dimension).trans
      (diagonal_lower_bound D.long_bound (by norm_num) (by norm_num)).1
  have b:(D.dimension/4-1)*diagonal D.dimension D.spin (1/2)≤deriv (crossing D.dimension D.spin) (1/2) := by
    rw [(crossing_slope D.long_bound).2];norm_num at h;linarith
  exact ⟨b,(mul_nonneg (by linarith) A).trans b⟩

#print axioms crossing_slope
#print axioms heavy_sign
end AdS5CFT4.SUSY.CrossSlope

import AdS5CFT4.Perturbative.QSCVerticalTailPower
import AdS5CFT4.Perturbative.QSCKonishiHighAsymptotics
import AdS5CFT4.Perturbative.QSCGlobalUpperTransport

/-! Quantitative actual finite-transfer error on a
regular high orbit, using the true order-33 physical
seed defect and the actual discrete vertical p-series
tail. The cutoff error is O((Im z+n−1)^−16), not a
formal asymptotic correction. Constants are explicit
in the existing genuine analytic SeedBounds. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def verticalMajor(c y:ℝ)(k:ℕ):ℝ:=c^2/(y+(k:ℝ))^17

theorem vertical_major_summable(c y:ℝ)(Y:1<y):Summable (verticalMajor c y):=by
  have H:= (inverse17_summable (y-1) (by linarith)).mul_left (c^2)
  apply H.congr
  intro n
  unfold verticalMajor
  rw [show y-1+1+(n:ℝ)=y+(n:ℝ) by ring]
  ring

theorem vertical_major_tail(c y:ℝ)(Y:1<y)(n:ℕ):
    (∑'k,verticalMajor c y (n+k))≤c^2/(y+(n:ℝ)-1)^16:=by
  have G:0<y+(n:ℝ)-1:=by linarith [show 0≤(n:ℝ) by positivity]
  have A:=inverse17_tail (y+(n:ℝ)-1) G
  have H:(fun k:ℕ=>verticalMajor c y (n+k))=(fun k:ℕ=>c^2*(1/((y+(n:ℝ)-1)+1+(k:ℝ))^17)):=by
    funext k
    unfold verticalMajor
    push_cast
    rw [show y+(n:ℝ)-1+1+(k:ℝ)=y+((n:ℝ)+(k:ℝ)) by ring]
    ring
  rw [H,tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left A (sq_nonneg _)).trans_eq (by ring)

theorem orbit_vertical_major {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(n:ℕ):
    ‖S.defects z n‖≤verticalMajor B.cap z.im n:=by
  have H:=actual_seed_defect_bound S B D E N (rising z n) (high_rising _ _ Z n)
  have Y:0<z.im+(n:ℝ):=by linarith [Z.1,show 0≤(n:ℝ) by positivity]
  have J: z.im+(n:ℝ)≤‖rising z n‖:=by
    have A:=Complex.abs_im_le_norm (rising z n)
    rwa [rising_im,abs_of_pos Y] at A
  unfold verticalMajor
  apply H.trans
  apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos Y _)
  exact pow_le_pow_left₀ Y.le J _

def actualTailRate(c y:ℝ)(n:ℕ):ℝ:=
  Real.exp (c^2/(y-1)^16)*c^2/(y+(n:ℝ)-1)^16

theorem ordered_vertical_tail {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(n:ℕ):
    dist (ordered (S.defects z) n) (orderedLimit (S.defects z))≤actualTailRate B.cap z.im n:=by
  have U:=ordered_uniform_tail (S.defects z) (verticalMajor B.cap z.im) (vertical_major_summable _ _ Z.1)
    (orbit_vertical_major S B D E N z Z) n
  have A:=vertical_major_tail B.cap z.im Z.1 0
  simp only [Nat.cast_zero,add_zero,zero_add] at A
  have H:=vertical_major_tail B.cap z.im Z.1 n
  rw [tsum_mul_left] at U
  unfold actualTailRate
  calc
    _≤Real.exp (∑'k,verticalMajor B.cap z.im k)*(∑'k,verticalMajor B.cap z.im (n+k)):=U
    _≤Real.exp (B.cap^2/(z.im-1)^16)*(B.cap^2/(z.im+(n:ℝ)-1)^16):=
      mul_le_mul (Real.exp_le_exp.mpr A) H (tsum_nonneg (fun k=>by unfold verticalMajor;exact div_nonneg (sq_nonneg _) (pow_nonneg (by linarith [Z.1,show 0≤((n+k:ℕ):ℝ) by positivity]) _))) (Real.exp_nonneg _)
    _=_:=by ring

theorem finite_actual_high_error {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(n:ℕ):
    ‖zChain (physicalPChart p) (physicalRChart r) z n*S.full (rising z n)-S.highQ z‖≤
      ‖S.full z‖*actualTailRate B.cap z.im n:=by
  have H:=ordered_vertical_tail S B D E N z Z n
  rw [dist_eq_norm] at H
  rw [←actual_finite_seed _ _ _ _ (fun i=>high_full_seed_det S B _ (high_rising _ _ Z i)) n]
  unfold KinMatrixSeed.highQ builtQ
  rw [←mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))

#print axioms orbit_vertical_major
#print axioms ordered_vertical_tail
#print axioms finite_actual_high_error
end AdS5CFT4.Perturbative.QSC.MixedQ

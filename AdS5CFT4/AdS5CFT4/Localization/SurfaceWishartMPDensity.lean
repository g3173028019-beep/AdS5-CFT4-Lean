import AdS5CFT4.Localization.Semicircle
/-! Independent actual continuous Marchenko–Pastur spectral moment
integral in the rectangular color-fraction convention. For positive
degree the possible atom at zero contributes exactly zero. The
affine chart reduces the literal density integral to the genuine
semicircle moments; no planar permutation enumeration is used. -/
noncomputable section
open Real Finset MeasureTheory
open scoped Interval
namespace AdS5CFT4.Localization.SurfaceWishart
open AdS5CFT4.Localization
def bandLow(α β:ℝ):ℝ:=α+β-2*sqrt (α*β)
def bandHigh(α β:ℝ):ℝ:=α+β+2*sqrt (α*β)
def mpMoment(α β:ℝ)(k:ℕ):ℝ:=
  (1/(2*π))*∫ x in bandLow α β..bandHigh α β,sqrt ((bandHigh α β-x)*(x-bandLow α β))*x^(k-1)
theorem mp_affine{α β:ℝ}(H:0<α)(K:0<β)(k:ℕ):
    mpMoment α β k=α*β*semicircle (fun y↦(α+β+sqrt (α*β)*y)^(k-1)):=by
  let u:=α+β
  let c:=sqrt (α*β)
  have C:0<c:=sqrt_pos.mpr (mul_pos H K)
  have S:c^2=α*β:=sq_sqrt (mul_nonneg H.le K.le)
  let g:=fun x:ℝ↦sqrt ((u+2*c-x)*(x-(u-2*c)))*x^(k-1)
  have A:=intervalIntegral.integral_comp_mul_deriv (a:=(-2:ℝ)) (b:=2)
    (f:=fun y:ℝ↦u+c*y) (f':=fun _↦c) (g:=g)
    (fun y _↦by simpa using ((hasDerivAt_id y).const_mul c).const_add u)
    (by fun_prop) (by unfold g;fun_prop)
  have E(y:ℝ):g (u+c*y)*c=c^2*(sqrt (4-y^2)*(u+c*y)^(k-1)):=by
    unfold g
    rw [show (u+2*c-(u+c*y))*(u+c*y-(u-2*c))=c^2*(4-y^2) by ring,
      sqrt_mul (sq_nonneg c),sqrt_sq C.le]
    ring
  simp_rw [Function.comp_apply,E,intervalIntegral.integral_const_mul] at A
  unfold mpMoment bandLow bandHigh semicircle
  change (1/(2*π))*(∫x in u-2*c..u+2*c,g x)=α*β*((1/(2*π))*(∫y in (-2:ℝ)..2,sqrt (4-y^2)*(u+c*y)^(k-1)))
  rw [show u-2*c=u+c*(-2) by ring,show u+2*c=u+c*2 by ring,←A,S]
  ring
theorem mp_first{α β:ℝ}(H:0<α)(K:0<β):mpMoment α β 1=α*β:=by
  rw [mp_affine H K]
  simp
theorem mp_second{α β:ℝ}(H:0<α)(K:0<β):mpMoment α β 2=α*β*(α+β):=by
  rw [mp_affine H K]
  have E:semicircle (fun y↦α+β+sqrt (α*β)*y)=(α+β)*semicircle (fun _↦1)+sqrt (α*β)*semicircle (fun y↦y):=by
    unfold semicircle
    have F:(fun y:ℝ↦sqrt (4-y^2)*(α+β+sqrt (α*β)*y))=
      (fun y:ℝ↦(α+β)*(sqrt (4-y^2)*1)+sqrt (α*β)*(sqrt (4-y^2)*y)):=by funext y;ring
    rw [F,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  simp only [Nat.reduceSub,pow_one,E,semicircle_mass]
  have Z:=semicircle_odd_moment 0
  norm_num at Z
  rw [Z]
  ring
#print axioms mp_affine
#print axioms mp_first
#print axioms mp_second
end AdS5CFT4.Localization.SurfaceWishart

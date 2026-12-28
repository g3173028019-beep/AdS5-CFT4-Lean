import AdS5CFT4.Localization.DGWGapGaussian
/-! # Actual finite-area Gaussian bridge underlying concentric DGRT loops
Giombi--Pestun--Ricci arXiv:0905.0665 Eq.(8.34), Eq.(8.59–60).
The original zero-instanton matrix chain uses all face areas δ>0
and Dirichlet endpoints. This file builds the actual finite-time
Gaussian linear bridge and its area Green covariance, without a
continuum stochastic path or non-Abelian compact heat-kernel claim.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ProbabilityTheory
namespace AdS5CFT4.Localization.SphereBridge
open DGWGapGaussian
def totalArea{m:ℕ}(d:Fin m→ℝ):ℝ:=∑j,d j
def mask{m:ℕ}(i:ℕ)(j:Fin m):ℝ:=if j.val < i then 1 else 0
def area{m:ℕ}(d:Fin m→ℝ)(i:ℕ):ℝ:=∑j,d j*mask i j
def coeff{m:ℕ}(d:Fin m→ℝ)(i:ℕ)(j:Fin m):ℝ:=
    sqrt (d j)*(mask i j-area d i/totalArea d)
def bridge{m:ℕ}(d:Fin m→ℝ)(i:ℕ)(z:cartan m):ℝ:=lin (coeff d i) z
def green(A s t:ℝ):ℝ:=min s t-s*t/A
theorem total_pos{m:ℕ}(M:0<m){d:Fin m→ℝ}(D:∀j,0<d j):0<totalArea d:=by
  letI:Nonempty (Fin m):=⟨⟨0,M⟩⟩
  exact sum_pos (fun j _↦D j) univ_nonempty
theorem area_zero{m:ℕ}(d:Fin m→ℝ):area d 0=0:=by simp [area,mask]
theorem area_last{m:ℕ}(d:Fin m→ℝ):area d m=totalArea d:=by
  unfold area totalArea
  apply sum_congr rfl
  intro j _;simp [mask,j.isLt]
theorem area_mono{m:ℕ}{d:Fin m→ℝ}(D:∀j,0≤d j):Monotone (area d):=by
  intro i k H
  unfold area
  apply sum_le_sum
  intro j J
  apply mul_le_mul_of_nonneg_left _ (D j)
  unfold mask
  split_ifs <;>norm_num <;>omega
theorem mask_product{m:ℕ}(i k:ℕ)(H:i≤k)(j:Fin m):mask i j*mask k j=mask i j:=by
  unfold mask
  split_ifs <;>norm_num <;>omega
theorem bridge_coeff_dot{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)
    (A:totalArea d≠0)(i k:ℕ)(I:i≤k):
    ∑j,coeff d i j*coeff d k j=area d i-area d i*area d k/totalArea d:=by
  let s:=area d i/totalArea d
  let t:=area d k/totalArea d
  have E(j:Fin m):coeff d i j*coeff d k j=d j*mask i j-d j*mask i j*t-
      d j*mask k j*s+d j*(s*t):=by
    unfold coeff
    change sqrt (d j)*(mask i j-s)*(sqrt (d j)*(mask k j-t))=_
    calc _=(sqrt (d j))^2*(mask i j-s)*(mask k j-t):=by ring
         _=d j*(mask i j-s)*(mask k j-t):=by rw [sq_sqrt (D j)]
         _=d j*(mask i j*mask k j)-d j*mask i j*t-d j*mask k j*s+d j*(s*t):=by ring
         _=_:=by rw [mask_product i k I]
  simp_rw [E,sum_add_distrib,sum_sub_distrib,←sum_mul]
  change area d i-area d i*t-area d k*s+totalArea d*(s*t)=_
  dsimp [s,t]
  field_simp [A] <;>ring
theorem bridge_cov{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:totalArea d≠0)(i k:ℕ):
    cov[bridge d i,bridge d k;gaussianCartan m]=green (totalArea d) (area d i) (area d k):=by
  unfold bridge
  rw [lin_cov]
  rcases le_total i k with H|H
  · rw [bridge_coeff_dot d D A i k H,green,min_eq_left (area_mono D H)]
  · simp_rw [mul_comm (coeff d i _) (coeff d k _)]
    rw [bridge_coeff_dot d D A k i H,green,min_eq_right (area_mono D H)]
    ring
theorem bridge_mean{m:ℕ}(d:Fin m→ℝ)(i:ℕ):∫z,bridge d i z ∂gaussianCartan m=0:=lin_mean _
theorem bridge_gaussian{m:ℕ}(d:Fin m→ℝ)(i:ℕ):HasGaussianLaw (bridge d i) (gaussianCartan m):=lin_gaussian _
theorem bridge_pair_gaussian{m:ℕ}(d:Fin m→ℝ)(i k:ℕ):
    HasGaussianLaw (fun z↦(bridge d i z,bridge d k z)) (gaussianCartan m):=lin_joint _ _
theorem bridge_zero{m:ℕ}(d:Fin m→ℝ)(z:cartan m):bridge d 0 z=0:=by
  simp [bridge,lin,coeff,mask,area_zero]
theorem bridge_last{m:ℕ}(d:Fin m→ℝ)(A:totalArea d≠0)(z:cartan m):bridge d m z=0:=by
  unfold bridge lin coeff
  rw [area_last,div_self A]
  simp [mask,Fin.isLt]
theorem bridge_physical_scale{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)
    (g:ℝ)(i k:ℕ):
    cov[(fun z↦g/sqrt (totalArea d)*bridge d i z),
      (fun z↦g/sqrt (totalArea d)*bridge d k z);gaussianCartan m]=
      (g^2/totalArea d)*green (totalArea d) (area d i) (area d k):=by
  rw [covariance_const_mul_left,covariance_const_mul_right,bridge_cov d D A.ne']
  have E:sqrt (totalArea d)≠0:=(sqrt_pos.mpr A).ne'
  calc _=(g/sqrt (totalArea d))^2*green (totalArea d) (area d i) (area d k):=by ring
       _=_:=by rw [div_pow,sq_sqrt A.le]
#print axioms bridge_coeff_dot
#print axioms bridge_cov
#print axioms bridge_physical_scale
end AdS5CFT4.Localization.SphereBridge

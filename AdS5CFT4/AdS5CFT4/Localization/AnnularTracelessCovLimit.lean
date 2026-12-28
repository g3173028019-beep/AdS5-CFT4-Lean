import AdS5CFT4.Localization.AnnularTracelessMeanLimit
/-! Exact finite-degree covariance recursion and rank limit.
All remaining center terms are finite sums. Terms with positive
center degree multiplying lower connected covariances vanish.
The only product-of-means term surviving is one center quantum
on each trace. No central-limit assumption is made. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnularCenter

def pairs(p q:ℕ):Finset (ℕ×ℕ):=(range (p+1)×ˢrange (q+1)).erase (0,0)
def lowerCov(n p q:ℕ)(z:ℕ×ℕ):ℝ:=
  coefficient (n+2) p z.1*coefficient (n+2) q z.2*moment (z.1+z.2)*
    covarianceSU n (p-z.1) (q-z.2)
def centerCov(n p q h k:ℕ):ℝ:=
  coefficient (n+2) p h*coefficient (n+2) q k*
    (moment (h+k)-moment h*moment k)*meanSU n (p-h)*meanSU n (q-k)
def centerScaled(n p q h k:ℕ):ℝ:=
  (p.choose (h+1):ℝ)*(q.choose (k+1):ℝ)*inverseRank n^(h+k)*
    (moment (h+k+2)-moment (h+1)*moment (k+1))*
    normalizedMean n (p-(h+1))*normalizedMean n (q-(k+1))

theorem center_scaled_exact(n p q h k:ℕ):
    centerCov n p q (h+1) (k+1)=centerScaled n p q h k:=by
  have H:(n+2:ℝ)≠0:=by positivity
  unfold centerCov centerScaled normalizedMean
  rw [coefficient_form,coefficient_form]
  have E:(h+1)+(k+1)=h+k+2:=by omega
  rw [E,pow_succ (inverseRank n) h,pow_succ (inverseRank n) k,pow_add]
  unfold inverseRank
  field_simp <;> ring

@[simp] theorem center_left_zero(n p q k:ℕ):centerCov n p q 0 k=0:=by simp [centerCov]
@[simp] theorem center_right_zero(n p q h:ℕ):centerCov n p q h 0=0:=by simp [centerCov]

theorem cov_triangular(n p q:ℕ):
    covarianceSU n p q=Annular.connected n p q-
      (∑z∈pairs p q,lowerCov n p q z)-
      (∑h∈range p,∑k∈range q,centerScaled n p q h k):=by
  have H:=covariance_expand n p q
  simp_rw [mul_add,sum_add_distrib] at H
  have A:(∑h∈range (p+1),∑k∈range (q+1),
      coefficient (n+2) p h*coefficient (n+2) q k*(moment (h+k)*covarianceSU n (p-h) (q-k)))=
      (∑z∈pairs p q,lowerCov n p q z)+covarianceSU n p q:=by
    have E:(∑h∈range (p+1),∑k∈range (q+1),
      coefficient (n+2) p h*coefficient (n+2) q k*(moment (h+k)*covarianceSU n (p-h) (q-k)))=
      ∑z∈range (p+1)×ˢrange (q+1),lowerCov n p q z:=by
      rw [sum_product]
      apply sum_congr rfl;intro h _
      apply sum_congr rfl;intro k _
      unfold lowerCov;ring
    rw [E,←sum_erase_add _ _ (show (0,0)∈range (p+1)×ˢrange (q+1) by simp)]
    simp [pairs,lowerCov]
  have B:(∑h∈range (p+1),∑k∈range (q+1),
      coefficient (n+2) p h*coefficient (n+2) q k*((moment (h+k)-moment h*moment k)*meanSU n (p-h)*meanSU n (q-k)))=
      ∑h∈range p,∑k∈range q,centerScaled n p q h k:=by
    have J:(∑h∈range (p+1),∑k∈range (q+1),
      coefficient (n+2) p h*coefficient (n+2) q k*((moment (h+k)-moment h*moment k)*meanSU n (p-h)*meanSU n (q-k)))=
      ∑h∈range (p+1),∑k∈range (q+1),centerCov n p q h k:=by
      apply sum_congr rfl;intro h _
      apply sum_congr rfl;intro k _
      unfold centerCov;ring
    rw [J,sum_range_succ']
    simp only [center_left_zero,sum_const_zero,add_zero]
    apply sum_congr rfl;intro h _
    rw [sum_range_succ']
    simp only [center_right_zero,add_zero,center_scaled_exact]
  rw [A,B] at H
  linarith only [H]

def centerCorrection(p q:ℕ):ℝ:=(p:ℝ)*(q:ℝ)*semicircleMoment (p-1)*semicircleMoment (q-1)
def limitCov(p q:ℕ):ℝ:=Annular.annularCoefficient p q-centerCorrection p q

theorem center_scaled_limit(p q h k:ℕ):
    Tendsto (fun n:ℕ↦centerScaled n p q h k) atTop
      (𝓝 (if h+k=0 then centerCorrection p q else 0)):=by
  have A:=(inverse_rank_limit.pow (h+k)).const_mul ((p.choose (h+1):ℝ)*(q.choose (k+1):ℝ))
  have B:=((A.mul_const (moment (h+k+2)-moment (h+1)*moment (k+1))).mul
      (normalized_mean_limit (p-(h+1)))).mul (normalized_mean_limit (q-(k+1)))
  unfold centerScaled
  by_cases H:h+k=0
  · have J:h=0∧k=0:=by omega
    rcases J with ⟨rfl,rfl⟩
    simpa [centerCorrection] using B
  · rw [if_neg H]
    simpa [zero_pow H] using B

theorem product_means_limit(p q:ℕ):
    Tendsto (fun n:ℕ↦∑h∈range p,∑k∈range q,centerScaled n p q h k) atTop
      (𝓝 (centerCorrection p q)):=by
  have H:=tendsto_finsetSum (range p) (fun h _↦tendsto_finsetSum (range q)
    (fun k _↦center_scaled_limit p q h k))
  have E:(∑h∈range p,∑k∈range q,if h+k=0 then centerCorrection p q else 0)=centerCorrection p q:=by
    by_cases P:p=0
    · simp [P,centerCorrection]
    by_cases Q:q=0
    · simp [Q,centerCorrection]
    rw [sum_eq_single 0]
    · simp only [zero_add]
      rw [sum_eq_single 0]
      · simp
      · intro k _ K;simp [K]
      · simp [Q]
    · intro h _ H
      apply sum_eq_zero
      intro k _
      simp [H]
    · simp [P]
  rw [E] at H
  exact H

theorem lower_cov_decay(p q:ℕ)(z:ℕ×ℕ)(Z:z∈pairs p q)
    (H:Tendsto (fun n:ℕ↦covarianceSU n (p-z.1) (q-z.2)) atTop
      (𝓝 (limitCov (p-z.1) (q-z.2)))):
    Tendsto (fun n:ℕ↦lowerCov n p q z) atTop (𝓝 0):=by
  have NE:z≠(0,0):=(mem_erase.mp Z).1
  have P:z.1≠0∨z.2≠0:=by
    by_contra! E;exact NE (Prod.ext E.1 E.2)
  have coefficient_lim (d h:ℕ):Tendsto (fun n:ℕ↦coefficient (n+2) d h) atTop
      (𝓝 (if h=0 then 1 else 0)):=by
    by_cases E:h=0
    · subst h;simp [coefficient_zero]
    · simpa [E] using coefficient_decay d h (by omega)
  have T:=(((coefficient_lim p z.1).mul (coefficient_lim q z.2)).mul_const (moment (z.1+z.2))).mul H
  rcases P with P|P
  · simpa [lowerCov,P] using T
  · simpa [lowerCov,P] using T

theorem covariance_limit_aux(d:ℕ):
    ∀ p q:ℕ,p+q=d→Tendsto (fun n:ℕ↦covarianceSU n p q) atTop (𝓝 (limitCov p q)):=by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p q D
    have T:Tendsto (fun n:ℕ↦∑z∈pairs p q,lowerCov n p q z) atTop (𝓝 0):=by
      have H:Tendsto (fun n:ℕ↦∑z∈pairs p q,lowerCov n p q z) atTop (𝓝 (∑_z∈pairs p q,(0:ℝ))):=by
        apply tendsto_finsetSum
        intro z Z
        have NE: z≠(0,0):=(mem_erase.mp Z).1
        have M:=mem_product.mp (mem_erase.mp Z).2
        have A:z.1≤p:=by have K:=mem_range.mp M.1;omega
        have B:z.2≤q:=by have K:=mem_range.mp M.2;omega
        have W:z.1≠0∨z.2≠0:=by
          by_contra! E;exact NE (Prod.ext E.1 E.2)
        have L:p-z.1+(q-z.2)<d:=by omega
        exact lower_cov_decay p q z Z (ih _ L _ _ rfl)
      simpa only [sum_const_zero] using H
    have S:=((Annular.measured_annular_limit p q).sub T).sub (product_means_limit p q)
    simp only [sub_zero] at S
    exact S.congr (fun n↦(cov_triangular n p q).symm)

theorem covariance_limit(p q:ℕ):
    Tendsto (fun n:ℕ↦covarianceSU n p q) atTop (𝓝 (limitCov p q)):=
  covariance_limit_aux (p+q) p q rfl

#print axioms cov_triangular
#print axioms covariance_limit
end AdS5CFT4.Localization.AnnularCenter

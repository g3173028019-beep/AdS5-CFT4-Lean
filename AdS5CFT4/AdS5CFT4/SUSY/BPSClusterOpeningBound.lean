import AdS5CFT4.SUSY.BPSClusterPairNorm
/-! Physical spectral consequence of the actual quadratic matrix limit:
all nonzero eigenvectors in the nearby isolated cluster obey the uniform
quadratic bound, even when individual eigenbranches are not differentiable
or uniquely labeled. The selected gap itself is measured by {Q,Q†}. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma actual_eigen_bound(M:Mat J)(v:J→ℂ)(NV:v≠0)(z:ℂ)(V:M*ᵥv=z•v):‖z‖≤‖M‖:=by
  have P:=Matrix.linfty_opNorm_mulVec M v
  rw [V,norm_smul] at P
  exact le_of_mul_le_mul_right P (norm_pos_iff.mpr NV)

lemma actual_scaled_gap_eigen(Q:Mat J)(r:ℝ)(a:ℝ)(v:J→ℂ)(e:ℝ)
    (P:zeroProjector Q r*ᵥv=v)(V:BPSGap Q*ᵥv=(e:ℂ)•v):
    (a • (BPSGap Q*zeroProjector Q r))*ᵥv=((a*e:ℝ):ℂ)•v:=by
  change (((a:ℂ)•(BPSGap Q*zeroProjector Q r))*ᵥv)=_
  rw [smul_mulVec,←mulVec_mulVec,P,V,smul_smul,Complex.ofReal_mul]

theorem actual_quadratic_opening_bound(Q:ℝ→Mat J)(t:ℝ)(D:Mat J)(dQ:HasDerivAt Q D t)
    (N:∀s,Q s*Q s=0)(r:ℝ)(hr:0<r)(G:contourFree (BPSGap (Q t)) 0 r)
    (Z:BPSGap (Q t)*zeroProjector (Q t) r=0):
    let M:=‖BPSGap (effectiveCharge (Q t) D r)‖+1
    ∀ᶠ s in 𝓝[≠] t,∀v:J→ℂ,v≠0→∀e:ℝ,
      zeroProjector (Q s) r*ᵥv=v→BPSGap (Q s)*ᵥv=(e:ℂ)•v→
      0≤e ∧ e≤M*(s-t)^2:=by
  dsimp only
  obtain ⟨_,_,T⟩:=actual_cluster_quadratic_gap Q t D dQ N r hr G Z
  have B:∀ᶠ s in 𝓝[≠] t,‖(((s-t)^2)⁻¹:ℝ) • (BPSGap (Q s)*zeroProjector (Q s) r)‖<
      ‖BPSGap (effectiveCharge (Q t) D r)‖+1:=
    T.norm.eventually_lt_const (by linarith)
  have NE:∀ᶠ s in 𝓝[≠] t,s≠t:=self_mem_nhdsWithin
  filter_upwards [B,NE] with s hs st
  intro v nv e P V
  have E:=actual_gap_energy_nonneg (Q s) v nv e V
  have F:=actual_eigen_bound _ v nv _ (actual_scaled_gap_eigen (Q s) r ((s-t)^2)⁻¹ v e P V)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at F
  have Gs:0<(s-t)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr st)
  refine ⟨E,?_⟩
  have H:((s-t)^2)⁻¹*e≤‖BPSGap (effectiveCharge (Q t) D r)‖+1:=F.trans hs.le
  exact (div_le_iff₀ Gs).mp (by simpa only [div_eq_mul_inv,mul_comm e] using H)

#print axioms actual_eigen_bound
#print axioms actual_scaled_gap_eigen
#print axioms actual_quadratic_opening_bound
end AdS5CFT4.SUSY.Riesz

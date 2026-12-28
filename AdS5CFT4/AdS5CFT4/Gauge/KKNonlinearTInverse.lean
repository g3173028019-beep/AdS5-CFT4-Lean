import AdS5CFT4.Gauge.KKNonlinearTBlock
/-! In any actual warped connection metric whose tangent block
has measured det K=Δ, the exterior inverse block is independent
of the angular gauge connection and equals Δ^{-1/2} g5^{-1}.
The generic cofactor result supplies the scalar uplift K condition. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators

def triangularInverse(C:Matrix T X ℝ):TotalMat:=triangular (-C)
theorem triangular_inverse_right(C:Matrix T X ℝ):triangular C*triangularInverse C=1:=by
  unfold triangularInverse triangular
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]
theorem triangular_inverse_left(C:Matrix T X ℝ):triangularInverse C*triangular C=1:=mul_eq_one_comm.mp (triangular_inverse_right C)

theorem scaledBase_inverse(g:BMat){Δ:ℝ}(hΔ:0<Δ)(hg:g.det≠0):
    (sqrt Δ•g)⁻¹=(sqrt Δ)⁻¹•g⁻¹:=by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
    inv_mul_cancel₀ (sqrt_ne_zero'.mpr hΔ),one_smul]

def blockAdapted(g K:BMat)(Δ L:ℝ):TotalMat:=
    Matrix.fromBlocks (sqrt Δ•g) 0 0 ((L^2/sqrt Δ)•K)
def blockAdaptedInverse(g K:BMat)(Δ L:ℝ):TotalMat:=
    Matrix.fromBlocks ((sqrt Δ•g)⁻¹) 0 0 (((L^2/sqrt Δ)•K)⁻¹)

theorem block_adapted_inverse_right(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hΔ:0<Δ)(hK:K.det=Δ)
    {L:ℝ}(hL:0<L):blockAdapted g K Δ L*blockAdaptedInverse g K Δ L=1:=by
  have hb:(sqrt Δ•g).det≠0:=by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (sqrt_ne_zero'.mpr hΔ)) hg
  have hF:((L^2/sqrt Δ)•K).det≠0:=by
    rw [Matrix.det_smul,hK]
    have P:0<L^2/sqrt Δ:=by positivity
    exact mul_ne_zero (pow_ne_zero _ P.ne') hΔ.ne'
  unfold blockAdapted blockAdaptedInverse
  rw [Matrix.fromBlocks_multiply]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF)]
  simp [Matrix.fromBlocks_one]

theorem actual_warped_block_inverse(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hΔ:0<Δ)(hK:K.det=Δ)
    {L:ℝ}(hL:0<L)(C:Matrix T X ℝ):
    (warpedBlock g K Δ L C)⁻¹=
      triangularInverse C*blockAdaptedInverse g K Δ L*(triangularInverse C)ᵀ:=by
  apply Matrix.inv_eq_right_inv
  have P:=triangular_inverse_right C
  have Q:=triangular_inverse_left C
  have H:=block_adapted_inverse_right g K hg hΔ hK hL
  have PT:(triangular C)ᵀ*(triangularInverse C)ᵀ=1:=by
    rw [←Matrix.transpose_mul,Q,Matrix.transpose_one]
  change ((triangular C)ᵀ*blockAdapted g K Δ L*triangular C)*
    (triangularInverse C*blockAdaptedInverse g K Δ L*(triangularInverse C)ᵀ)=1
  calc _=(triangular C)ᵀ*blockAdapted g K Δ L*(triangular C*triangularInverse C)*
      blockAdaptedInverse g K Δ L*(triangularInverse C)ᵀ:=by noncomm_ring
       _=1:=by rw [P,mul_one,show (triangular C)ᵀ*blockAdapted g K Δ L*blockAdaptedInverse g K Δ L=
            (triangular C)ᵀ*(blockAdapted g K Δ L*blockAdaptedInverse g K Δ L) by noncomm_ring,H,mul_one,PT]

theorem actual_external_inverse_block(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hΔ:0<Δ)(hK:K.det=Δ)
    {L:ℝ}(hL:0<L)(C:Matrix T X ℝ)(μ ν:X):
    (warpedBlock g K Δ L C)⁻¹ (.inl μ) (.inl ν)=(sqrt Δ)⁻¹*g⁻¹ μ ν:=by
  rw [actual_warped_block_inverse g K hg hΔ hK hL C]
  unfold triangularInverse triangular blockAdaptedInverse
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp [scaledBase_inverse g hΔ hg]

#print axioms actual_warped_block_inverse
#print axioms actual_external_inverse_block
end AdS5CFT4.Gauge.KKNonAbelian

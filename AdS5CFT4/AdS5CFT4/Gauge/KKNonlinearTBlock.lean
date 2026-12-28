import AdS5CFT4.Gauge.KKNonAbelianFrame
/-! Generic true warped block determinant and measured EH volume.
The angular metric K is arbitrary and its measured determinant Δ
is the sole algebraic input. This leaf does not instantiate the
inverse-matrix cofactor (checked separately in arbitrary dimension). -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators

def warpedBlock(g K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ):TotalMat:=
    (triangular C)ᵀ*Matrix.fromBlocks (sqrt Δ•g) 0 0 ((L^2/sqrt Δ)•K)*triangular C
theorem actual_warped_block_det(g K:BMat){Δ:ℝ}(hp:0<Δ)(hK:K.det=Δ)(L:ℝ)(C:Matrix T X ℝ):
    (((triangular C)ᵀ*(Matrix.fromBlocks (sqrt Δ•g) 0 0 ((L^2/sqrt Δ)•K):TotalMat)*triangular C).det)=
      L^10*Δ*g.det:=by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,triangular_det,one_mul,mul_one,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_smul,Matrix.det_smul,hK]
  simp only [X,T,Fintype.card_fin]
  field_simp [sqrt_ne_zero'.mpr hp]
  <;>ring


theorem actual_warped_block_volume(g K:BMat){Δ:ℝ}(hp:0<Δ)(hK:K.det=Δ)
    {L:ℝ}(hL:0<L)(C:Matrix T X ℝ):
    sqrt |(warpedBlock g K Δ L C).det|=L^5*sqrt Δ*sqrt |g.det|:=by
  unfold warpedBlock
  rw [actual_warped_block_det g K hp hK]
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hL.le _),abs_of_pos hp,
    sqrt_mul (mul_nonneg (pow_nonneg hL.le _) hp.le),sqrt_mul (pow_nonneg hL.le _),
    show L^10=(L^5)^2 by ring,sqrt_sq (pow_nonneg hL.le _)]
#print axioms actual_warped_block_det
#print axioms actual_warped_block_volume
end AdS5CFT4.Gauge.KKNonAbelian

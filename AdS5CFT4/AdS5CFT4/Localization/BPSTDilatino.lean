import AdS5CFT4.Localization.BPSTDiracGradient
/-! # The independently normalized shape solves the bulk spinor equation
For the standard Poincaré orthonormal frame of Euclidean AdS₅ with
radius one, Dslash = z(γᶻ∂z+γⁱ∂ᵢ)−2γᶻ. Source chirality γᶻ=−1 gives
m=+3/2 (the other carries −3/2); both dimensions are Δ=7/2. -/
open Matrix Real
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BPSTDilatino
open BPSTConnection BPSTClifford BPSTDiracGradient
def slashD (F:ℝ→X→Mat) (z:ℝ) (q:X):Mat :=
  z • (gz*dzMat F z q+∑i:Fin 4,g i*dxMat F z q i) -
    (2:ℝ) • (gz*F z q)
private theorem tangential {z:ℝ} (h:0<z) (q:X) :
    (∑i:Fin 4,g i*dxMat kernel z q i) =
      (4*f z q) • (1:Mat)+c z q • (lin q*Y z q) := by
  simp_rw [actual_x h,Matrix.mul_add,Matrix.mul_smul,gg,←smul_smul (c z q) _ _,
    Finset.sum_add_distrib,←Finset.smul_sum,lin,Finset.sum_mul,Matrix.smul_mul]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  congr 1;module
private theorem flat {z:ℝ} (h:0<z) (q:X) :
    gz*dzMat kernel z q+(∑i:Fin 4,g i*dxMat kernel z q i) =
       (5*f z q) • (1:Mat)+(7*f z q/(2*z)) • (gz*Y z q)+ c z q • (Y z q*Y z q) := by
  rw [actual_z h,tangential h,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,zz]
  conv_rhs => enter [2,2,1];rw [Y]
  rw [Matrix.add_mul,Matrix.smul_mul];module
theorem dirac {z:ℝ} (h:0<z) (q:X) : slashD kernel z q=(-3/2:ℝ) • (kernel z q*gz) := by
  unfold slashD;rw [flat h,square];unfold kernel;rw [Matrix.mul_smul,Matrix.smul_mul]
  have H:=chirality z q
  have V : Y z q*gz=(2*z) • (1:Mat)-gz*Y z q := by rw [←H];abel
  rw [V];simp only [smul_add,smul_smul,smul_sub]
  have C0 : z*(c z q*D z q)= -8*(z*f z q) := by unfold c;field_simp [(dpos h q).ne'] <;>ring
  have C1 : z*(7*f z q/(2*z))=(7/2)*f z q := by field_simp [h.ne'] <;>ring
  rw [C0,C1];module
theorem affinity {z:ℝ} (h:0<z) (q:X) : f z q=(z^4/(D z q)^4)/√z := by
  have P : z^(7/2:ℝ)*√z=z^4 := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add h,show (7/2:ℝ)+1/2=(4:ℕ) by norm_num,Real.rpow_natCast]
  unfold f;field_simp [(sqrt_pos.mpr h).ne',(dpos h q).ne'];nlinarith only [P]
/-- The two upper Weyl source blocks are exactly the η and ξ insertions
from the broken supersymmetry variation, modulo the separate color
coefficient 48. This is not merely a Δ=4 scalar propagator comparison. -/
theorem upper_blocks {z:ℝ} (h:0<z) (q:X) (i j:Fin 2) :
    kernel z q (.inl i) (.inl j)=((z^4/(D z q)^4*√z:ℝ):ℂ)*(1:BPSTWeylSpin.M) i j ∧
    kernel z q (.inl i) (.inr j)=((z^4/(D z q)^4/√z:ℝ):ℂ)*BPSTWeylSpin.slash q i j := by
  unfold kernel;rw [blocks,affinity h]
  simp only [Matrix.smul_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    RCLike.real_smul_eq_coe_mul (K:=ℂ),smul_eq_mul]
  constructor
  · have Q : z^4/(D z q)^4/√z*z=z^4/(D z q)^4*√z := by
      field_simp [(sqrt_pos.mpr h).ne',(dpos h q).ne'];nlinarith only [sq_sqrt h.le]
    have H: ((z^4/(D z q)^4/√z:ℝ):ℂ)*(z:ℂ)=((z^4/(D z q)^4*√z:ℝ):ℂ) := by exact_mod_cast Q
    rw [←mul_assoc];exact congrArg (fun t:ℂ ↦t*(1:BPSTWeylSpin.M) i j) H
  · rfl
#print axioms dirac
#print axioms upper_blocks
end AdS5CFT4.Localization.BPSTDilatino



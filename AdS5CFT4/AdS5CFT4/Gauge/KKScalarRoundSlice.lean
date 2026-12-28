import AdS5CFT4.Gauge.KKScalarNormalADM
import AdS5CFT4.Gauge.KKNonlinearTFibreReadout
/-! At the round point T=I with B=0 and one spacelike external
scalar derivative X=DT, the nine-dimensional normal slice
has four exterior directions and five true internal tangent
ones. Its original metric and first variation are the actual
blocks of the warped uplift; the preceding true horizontal
jet gives the fibre block, and normal ADM uses its inverse.
This is metric-only, not the complete IIB 20' kinetic action. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators Matrix
variable {ι κ τ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ][Fintype τ][DecidableEq τ]

def roundTangentD(X:PMat ι)(y:ι→ℝ)(V:Matrix ι κ ℝ):PMat κ:=
    Vᵀ*fibreDerivativeForm (1:PMat ι) X y*V
def roundSlice(G:PMat τ)(L:ℝ):SMat (τ⊕κ):=
    Matrix.fromBlocks G 0 0 (L^2•(1:PMat κ))
def roundSliceD(G:PMat τ)(L:ℝ)(X:PMat ι)(y:ι→ℝ)(V:Matrix ι κ ℝ):SMat (τ⊕κ):=
    Matrix.fromBlocks ((qWarp X y/2)•G) 0 0 (L^2•roundTangentD X y V)

theorem round_ident_warp(y:ι→ℝ)(hy:y ⬝ᵥ y=1):qWarp (1:PMat ι) y=1:=by
  unfold qWarp
  rw [Matrix.one_mulVec,hy]

theorem round_tangent_derivative(X:PMat ι)(y:ι→ℝ)(hy:y ⬝ᵥ y=1)(V:Matrix ι κ ℝ):
    roundTangentD X y V=Vᵀ*(-X-(qWarp X y/2)•1)*V:=by
  unfold roundTangentD fibreDerivativeForm relativeWarp
  rw [round_ident_warp y hy]
  simp

theorem round_tangent_readout(X:PMat ι)(hs:Xᵀ=X)(tr:X.trace=0)(y:ι→ℝ)(hy:y ⬝ᵥ y=1)
    (V:Matrix ι κ ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0)
    (n:Fintype.card ι=6):
    (roundTangentD X y V).trace=-(3/2)*qWarp X y ∧
      (roundTangentD X y V*roundTangentD X y V).trace=
        (X*X).trace-2*qWarp (X*X) y+(5/4)*(qWarp X y)^2:=by
  have h:qWarp (1:PMat ι) y≠0:=by rw [round_ident_warp y hy];norm_num
  have E:tangentDeformation (1:PMat ι) X y V=roundTangentD X y V:=by
    unfold tangentDeformation roundTangentD
    rw [inv_one,Matrix.mul_one,ortho,inv_one,one_mul]
  have A:=actual_tangent_trace_pair (1:PMat ι) X (by simp) (by simp) y h V ortho proj tan
  have F:=actual_warped_fibre_trace (1:PMat ι) X (by simp) y h (by simp [tr])
  have S:=actual_warped_fibre_square (1:PMat ι) X (by simp) y h (by simp [tr])
  rw [E] at A
  rw [n] at F S
  unfold relativeWarp at F S
  rw [round_ident_warp y hy] at F S
  simp only [inv_one,mul_one,div_one,Nat.cast_ofNat] at F S
  constructor
  · rw [A.1,F]
    ring
  · rw [A.2,S]
    ring

theorem actual_round_slice_det(G:PMat τ)(hG:G.det≠0){L:ℝ}(hL:0<L):
    (roundSlice (κ:=κ) G L).det≠0:=by
  unfold roundSlice
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_smul,Matrix.det_one,mul_one]
  exact mul_ne_zero hG (pow_ne_zero _ (pow_ne_zero _ hL.ne'))

theorem actual_round_slice_inverse(G:PMat τ)(hG:G.det≠0){L:ℝ}(hL:0<L):
    (roundSlice (κ:=κ) G L)⁻¹=Matrix.fromBlocks G⁻¹ 0 0 ((L^2)⁻¹•(1:PMat κ)):=by
  apply Matrix.inv_eq_right_inv
  unfold roundSlice
  rw [Matrix.fromBlocks_multiply,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG)]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hL.ne'),
    Matrix.fromBlocks_one]

theorem actual_round_slice_W(G:PMat τ)(hG:G.det≠0){L:ℝ}(hL:0<L)
    (X:PMat ι)(y:ι→ℝ)(V:Matrix ι κ ℝ):
    (roundSlice G L)⁻¹*roundSliceD G L X y V=
      Matrix.fromBlocks ((qWarp X y/2)•(1:PMat τ)) 0 0 (roundTangentD X y V):=by
  rw [actual_round_slice_inverse G hG hL]
  unfold roundSliceD
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG),
    mul_inv_cancel₀ (pow_ne_zero 2 hL.ne')]

theorem actual_round_sliceD_symm(G:PMat τ)(hg:Gᵀ=G)(L:ℝ)(X:PMat ι)(hx:Xᵀ=X)
    (y:ι→ℝ)(hy:y ⬝ᵥ y=1)(V:Matrix ι κ ℝ):
    (roundSliceD G L X y V)ᵀ=roundSliceD G L X y V:=by
  unfold roundSliceD
  rw [round_tangent_derivative X y hy,Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_smul,Matrix.transpose_zero,hg,Matrix.transpose_mul,
    Matrix.transpose_sub,Matrix.transpose_neg,hx,Matrix.transpose_one,Matrix.transpose_transpose]
  congr 1
  rw [Matrix.mul_assoc]

theorem actual_round_normal_metric_kinetic(G:PMat τ)(hG:G.det≠0)(hg:Gᵀ=G){L:ℝ}(hL:0<L)
    (X:PMat ι)(hs:Xᵀ=X)(tr:X.trace=0)(y:ι→ℝ)(hy:y ⬝ᵥ y=1)
    (V:Matrix ι κ ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0)
    (n:Fintype.card ι=6)(m:Fintype.card τ=4):
    normalADM 1 (qWarp X y/2) (roundSlice G L) (roundSliceD G L X y V)=
      (-(X*X).trace+2*qWarp (X*X) y-2*(qWarp X y)^2)/4:=by
  have A:=round_tangent_readout X hs tr y hy V ortho proj tan n
  rw [actual_normal_ADM (by norm_num) _ _ _ (actual_round_slice_det G hG hL)
    (actual_round_sliceD_symm G hg L X hs y hy V),actual_round_slice_W G hG hL]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.trace_fromBlocks,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul,m,A.1,A.2]
  push_cast
  ring
#print axioms actual_round_slice_W
#print axioms round_tangent_readout
#print axioms actual_round_normal_metric_kinetic
end AdS5CFT4.Gauge.KKNonAbelian

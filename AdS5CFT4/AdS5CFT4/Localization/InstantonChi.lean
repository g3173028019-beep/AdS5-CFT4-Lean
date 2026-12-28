import AdS5CFT4.Localization.InstantonFermionicGaussian
import AdS5CFT4.Moduli.D3Flux
/-! # The six real Hubbard–Stratonovich coordinates at instanton number one
The SU(4) reality condition pairs the three complex antisymmetric entries
with their conjugates. Compute the determinant, do not assume it is radial.
The 8(N−2) lifted Grassmann variables give this factor by actual saturation. -/
open Matrix Complex
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.InstantonChi
open AdS5CFT4.Moduli InstantonFermionicGaussian
def skew (a b c d e f:ℂ) : Mat 4 := !![0,a,b,c;-a,0,d,e;-b,-d,0,f;-c,-e,-f,0]
theorem pf (a b c d e f:ℂ) : (skew a b c d e f).det=(a*f-b*e+c*d)^2 := by
  rw [Matrix.det_succ_row_zero];simp [skew,Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,
    Fin.succAbove,Fin.succ,Fin.castSucc] <;>ring
def pair (x:D3Transverse) (i j:Fin 6):ℂ:=(x i:ℂ)+(x j:ℂ)*I
def bounded (x:D3Transverse):Mat 4 :=
  let a:=pair x 0 1
  let b:=pair x 2 3
  let c:=pair x 4 5
  skew a b c (conj c) (-conj b) (conj a)
def scale : ℂ:=((Real.sqrt 8:ℝ):ℂ)⁻¹
def chi (x:D3Transverse):Mat 4:=scale • bounded x
private theorem pair_norm (x:D3Transverse) (i j:Fin 6):pair x i j*conj (pair x i j)=(x i^2+x j^2:ℝ) := by
  unfold pair;simp [Complex.conj_ofReal];push_cast;ring_nf;norm_num [Complex.I_sq] <;>ring
theorem determinant_raw (x:D3Transverse) : (bounded x).det=(‖x‖^4:ℝ) := by
  unfold bounded;rw [pf];simp only [mul_neg,sub_neg_eq_add,pair_norm]
  have E:=transverseSq_norm x
  unfold transverseSq at E
  simp only [Fin.sum_univ_six] at E
  rw [show ‖x‖^4=(‖x‖^2)^2 by ring,←E];push_cast;ring
theorem determinant_chi (x:D3Transverse) : (chi x).det=((‖x‖^4/64:ℝ):ℂ) := by
  rw [chi,Matrix.det_smul,Fintype.card_fin,determinant_raw]
  have H:scale^4=(1/64:ℂ):=by
    have D:(Real.sqrt 8:ℝ)^2=8:=Real.sq_sqrt (by norm_num)
    have C:((Real.sqrt 8:ℝ):ℂ)^2=8:=by exact_mod_cast D
    unfold scale;rw [inv_pow,show (4:ℕ)=2*2 by decide,pow_mul,C];norm_num
  rw [H];push_cast;ring
/-- n=N−2 color copies; each copy has four barred and four unbarred
components in the physical bilinear χ_AB. Stripped Gaussian convention. -/
def extra (n:ℕ) (x:D3Transverse) := ∏_i:Fin n,gaussian (chi x)
theorem saturated (n:ℕ) (x:D3Transverse) : extra n x=((‖x‖^(4*n)/64^n:ℝ):ℂ) := by
  unfold extra;simp only [determinant,determinant_chi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  push_cast;rw [pow_mul,div_pow]
#print axioms determinant_chi
#print axioms saturated
end AdS5CFT4.Localization.InstantonChi


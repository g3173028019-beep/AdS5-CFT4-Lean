import AdS5CFT4.SUSY.FiniteSchurSeedVector
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! A true two-parameter-point identity of the physical
Hermitian eigenvectors. Its difference quotient does not contain
a derivative of either eigenvector: this is the route to the
marginal Feynman--Hellmann derivative from mere state continuity. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def overlap(u v:Option I→ℂ):ℂ:=star u ⬝ᵥ v

def mixedRead(u:Option I→ℂ)(H:HMat I)(v:Option I→ℂ):ℂ:=
  overlap u (H *ᵥ v)

lemma overlap_self_normalized(v:Option I→ℂ)(hv:normVecSq v=1):overlap v v=1:=by
  unfold overlap
  rw [←normVecSq_dot,hv,Complex.ofReal_one]

lemma left_eigen_read(H:HMat I)(h:H.IsHermitian)(x:ℝ)(u v:Option I→ℂ)
    (E:H *ᵥ u=(x:ℂ) • u):
    mixedRead u H v=(x:ℂ)*overlap u v:=by
  have L:=congrArg star E
  change star (H *ᵥ u)=star ((x:ℂ) • u) at L
  have hh:star H=H:=h
  rw [Matrix.star_mulVec,←Matrix.star_eq_conjTranspose,hh] at L
  have Q:star ((x:ℂ) • u)=(x:ℂ) • star u:=by
    ext i
    simp [Pi.star_apply,Pi.smul_apply,smul_eq_mul,Complex.star_def]
  rw [Q] at L
  unfold mixedRead overlap
  rw [dotProduct_mulVec,L,smul_dotProduct,smul_eq_mul]

theorem actual_cross_FH(H₀ H₁:HMat I)(h:H₀.IsHermitian)(x₀ x₁:ℝ)
    (v₀ v₁:Option I→ℂ)(E₀:H₀ *ᵥ v₀=(x₀:ℂ) • v₀)
    (E₁:H₁ *ᵥ v₁=(x₁:ℂ) • v₁):
    mixedRead v₀ (H₁-H₀) v₁=((x₁:ℂ)-(x₀:ℂ))*overlap v₀ v₁:=by
  unfold mixedRead at *
  rw [Matrix.sub_mulVec]
  unfold overlap
  rw [dotProduct_sub,E₁,dotProduct_smul,smul_eq_mul]
  have L:=left_eigen_read H₀ h x₀ v₀ v₁ E₀
  unfold mixedRead overlap at L
  rw [L]
  ring

def matrixSlope(H:ℝ→HMat I)(t₀ t:ℝ):HMat I :=
  ((t-t₀:ℝ):ℂ)⁻¹ • (H t-H t₀)

lemma matrixSlope_entry(H:ℝ→HMat I)(t₀ t:ℝ)(i j:Option I):
    matrixSlope H t₀ t i j=slope (fun u=>H u i j) t₀ t:=by
  simp [matrixSlope,slope_def_module,Complex.real_smul,Complex.ofReal_inv]

theorem actual_FH_slope(H:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)(t₀ t:ℝ)
    (h:(H t₀).IsHermitian)
    (E₀:H t₀ *ᵥ v t₀=(E t₀:ℂ) • v t₀)(E₁:H t *ᵥ v t=(E t:ℂ) • v t):
    mixedRead (v t₀) (matrixSlope H t₀ t) (v t)=
      slope (fun s=>(E s:ℂ)) t₀ t*overlap (v t₀) (v t):=by
  unfold mixedRead matrixSlope
  rw [Matrix.smul_mulVec]
  unfold overlap
  rw [dotProduct_smul,smul_eq_mul]
  have Q:=actual_cross_FH (H t₀) (H t) h (E t₀) (E t) (v t₀) (v t) E₀ E₁
  unfold mixedRead overlap at Q
  rw [Q]
  simp only [slope_def_module,Complex.real_smul,Complex.ofReal_inv]
  ring

#print axioms actual_cross_FH
#print axioms actual_FH_slope
end AdS5CFT4.SUSY.FiniteSchur

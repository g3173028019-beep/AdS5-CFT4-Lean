import AdS5CFT4.SUSY.FiniteSchurSeedVector
/-! Actual initial read in an eigenframe. At vanishing
complementary column and nonzero seed phase, the constructed
isolated branch starts at the original physical seed itself,
not merely a nearby eigenvalue. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def pureSeed:Option I→ℂ
  | none=>1
  | some _=>0

theorem actual_initial_seed(H:HMat I)(h:H.IsHermitian)(x:ℝ)
    (G:∀i,x≠compE H h i)(Z:∀i,H (some i) none=0)
    (v:Option I→ℂ)(N:normVecSq v=1)(P:0<(v none).re)(Q:(v none).im=0)
    (E:H *ᵥ v=(x:ℂ) • v):
    x=seedEnergy H∧v=(pureSeed:Option I→ℂ):=by
  have R:∀i,H none (some i)=0:=by
    intro i
    have U:=congrFun (congrFun h (some i)) none
    change star (H none (some i))=H (some i) none at U
    rw [Z i] at U
    exact star_eq_zero.mp U
  have J:=congrFun E none
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,Pi.smul_apply,smul_eq_mul,R,
    zero_mul,Finset.sum_const_zero,add_zero] at J
  have nz:v none≠0:=by
    intro B
    rw [B,Complex.zero_re] at P
    linarith
  have A:(seedEnergy H:ℂ)=(x:ℂ):=by
    rw [seedEnergy_read H h]
    exact mul_right_cancel₀ nz J
  have X:x=seedEnergy H:=by exact_mod_cast A.symm
  have V:=actual_original_resolvent_vector H h x G v E
  have B:sourceColumn H=0:=by funext i;exact Z i
  rw [B,Matrix.mulVec_zero,smul_zero] at V
  have tail(i:I):v (some i)=0:=congrFun V i
  have U:Complex.normSq (v none)=1:=by
    simpa [normVecSq,Fintype.sum_option,tail] using N
  have re1:(v none).re=1:=by
    rw [Complex.normSq_apply,Q,mul_zero,add_zero] at U
    nlinarith
  refine ⟨X,?_⟩
  funext i
  cases i with
  | none => exact Complex.ext re1 Q
  | some i=>exact tail i

#print axioms actual_initial_seed
end AdS5CFT4.SUSY.FiniteSchur

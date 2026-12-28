import AdS5CFT4.SUSY.FiniteSchurResolventFrame
/-! Construct the literal normalized eigenvector by original-frame
reduced resolvent and a positive real seed coordinate. The gauge
is unique wherever the selected seed overlap is nonzero. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def seedVec(H:HMat I)(x:ℝ):Option I→ℂ
  | none => 1
  | some i => ((resolvent H x)⁻¹ *ᵥ sourceColumn H) i

def seedUnit(H:HMat I)(x:ℝ):Option I→ℂ :=
  ((Real.sqrt (normVecSq (seedVec H x)):ℂ)⁻¹) • seedVec H x

lemma seedVec_norm_pos(H:HMat I)(x:ℝ):0<normVecSq (seedVec H x):=by
  unfold normVecSq
  rw [Fintype.sum_option]
  change 0<Complex.normSq 1+∑i,Complex.normSq (seedVec H x (some i))
  rw [Complex.normSq_one]
  linarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>Complex.normSq_nonneg (seedVec H x (some i)))]

lemma normVecSq_smul(c:ℂ)(v:Option I→ℂ):
    normVecSq (c • v)=Complex.normSq c*normVecSq v:=by
  simp only [normVecSq,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]

lemma seedUnit_factor_sq(H:HMat I)(x:ℝ):
    Complex.normSq ((Real.sqrt (normVecSq (seedVec H x)):ℂ)⁻¹)=
      (normVecSq (seedVec H x))⁻¹:=by
  rw [Complex.normSq_inv,Complex.normSq_ofReal,←pow_two,
    Real.sq_sqrt (seedVec_norm_pos H x).le]

theorem seedUnit_norm(H:HMat I)(x:ℝ):normVecSq (seedUnit H x)=1:=by
  rw [seedUnit,normVecSq_smul,seedUnit_factor_sq,inv_mul_cancel₀ (seedVec_norm_pos H x).ne']

theorem seedUnit_phase(H:HMat I)(x:ℝ):0<(seedUnit H x none).re∧(seedUnit H x none).im=0:=by
  have P:=Real.sqrt_pos.2 (seedVec_norm_pos H x)
  change 0<(((Real.sqrt (normVecSq (seedVec H x)):ℂ)⁻¹)*1).re∧
    (((Real.sqrt (normVecSq (seedVec H x)):ℂ)⁻¹)*1).im=0
  rw [mul_one,←Complex.ofReal_inv]
  exact ⟨inv_pos.mpr P,by simp⟩

lemma original_seed_multiple(H:HMat I)(h:H.IsHermitian)(x:ℝ)(G:∀i,x≠compE H h i)
    (v:Option I→ℂ)(E:H *ᵥ v=(x:ℂ) • v):v=v none • seedVec H x:=by
  have J:=actual_original_resolvent_vector H h x G v E
  funext i
  cases i with
  | none => simp [seedVec]
  | some i => exact congrFun J i

theorem actual_seedUnit_read(H:HMat I)(h:H.IsHermitian)(x:ℝ)(G:∀i,x≠compE H h i)
    (v:Option I→ℂ)(hv:normVecSq v=1)(E:H *ᵥ v=(x:ℂ) • v):
    H *ᵥ seedUnit H x=(x:ℂ) • seedUnit H x∧
    Complex.normSq (seedUnit H x none)=Complex.normSq (v none):=by
  have J:=original_seed_multiple H h x G v E
  have N:=congrArg normVecSq J
  rw [hv,normVecSq_smul] at N
  have nz:v none≠0:=by
    intro K
    rw [K,Complex.normSq_zero,zero_mul] at N
    norm_num at N
  have K:=E
  rw [J,Matrix.mulVec_smul,smul_comm (x:ℂ) (v none)] at K
  have eig:H *ᵥ seedVec H x=(x:ℂ) • seedVec H x:=by
    funext i
    have Q:=congrFun K i
    simp only [Pi.smul_apply,smul_eq_mul] at Q ⊢
    exact mul_left_cancel₀ nz Q
  constructor
  · unfold seedUnit
    rw [Matrix.mulVec_smul,eig,smul_comm]
  · change Complex.normSq (((Real.sqrt (normVecSq (seedVec H x)):ℂ)⁻¹)*1)=_
    rw [mul_one,seedUnit_factor_sq]
    have pos:=seedVec_norm_pos H x
    field_simp
    linarith

#print axioms seedUnit_norm
#print axioms seedUnit_phase
#print axioms actual_seedUnit_read
end AdS5CFT4.SUSY.FiniteSchur

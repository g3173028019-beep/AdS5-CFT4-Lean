import AdS5CFT4.SUSY.FiniteSchurPhysicalRead
/-! The actual original-frame reduced resolvent of the isolated
finite Hermitian packet. Invertibility follows from the true
complementary spectral gap, not from a continuous complementary
diagonalizing frame. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def resolvent (H:HMat I)(x:ℝ):Matrix I I ℂ := (x:ℂ) • (1:Matrix I I ℂ)-comp H

def sourceColumn(H:HMat I):I→ℂ:=fun i=>H (some i) none

lemma rotated_resolvent(H:HMat I)(h:H.IsHermitian)(x:ℝ):
    star (compU H h)*resolvent H x*compU H h=
      Matrix.diagonal (fun i=>(x:ℂ)-(compE H h i:ℂ)):=by
  have W:star (compU H h)*compU H h=1:=
    Unitary.coe_star_mul_self (comp_hermitian h).eigenvectorUnitary
  have E:star (compU H h)*comp H*compU H h=Matrix.diagonal (fun i=>(compE H h i:ℂ)):=by
    simpa only [compU,compE,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,
      Unitary.conjStarAlgAut_star_apply] using
      (comp_hermitian h).conjStarAlgAut_star_eigenvectorUnitary
  unfold resolvent
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,W,E]
  ext i j
  by_cases J:i=j
  · subst j;simp [Matrix.diagonal_apply]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,J]

theorem actual_resolvent_det(H:HMat I)(h:H.IsHermitian)(x:ℝ)
    (G:∀i,x≠compE H h i):
    (resolvent H x).det≠0:=by
  have E:(star (compU H h)*resolvent H x*compU H h).det≠0:=by
    rw [rotated_resolvent,Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (by exact_mod_cast G i)
  intro J
  simp only [Matrix.det_mul,J,mul_zero,zero_mul] at E
  exact E rfl

lemma selected_resolvent_gap(H:HMat I)(h:H.IsHermitian)(x g:ℝ)(hg:0<g)
    (G:∀i,g≤|seedEnergy H-compE H h i|)(W:x∈window (seedEnergy H) g):
    ∀i,x≠compE H h i:=by
  intro i E
  have G' := G i
  rw [←E] at G'
  have L:=W.1
  have R:=W.2
  change seedEnergy H-g/2≤x at L
  change x≤seedEnergy H+g/2 at R
  have A:|seedEnergy H-x|≤g/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [G']

theorem original_complement_equation(H:HMat I)(x:ℝ)(v:Option I→ℂ)
    (E:H *ᵥ v=(x:ℂ) • v):
    resolvent H x *ᵥ (fun i=>v (some i))=v none • sourceColumn H:=by
  funext i
  have J:=congrFun E (some i)
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,Pi.smul_apply,smul_eq_mul] at J
  unfold resolvent
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,comp,sourceColumn]
  linear_combination -J

theorem actual_original_resolvent_vector(H:HMat I)(h:H.IsHermitian)(x:ℝ)
    (G:∀i,x≠compE H h i)(v:Option I→ℂ)(E:H *ᵥ v=(x:ℂ) • v):
    (fun i=>v (some i))=v none • ((resolvent H x)⁻¹ *ᵥ sourceColumn H):=by
  have J:=congrArg (fun w=>(resolvent H x)⁻¹ *ᵥ w) (original_complement_equation H x v E)
  change (resolvent H x)⁻¹ *ᵥ (resolvent H x *ᵥ (fun i=>v (some i)))=
    (resolvent H x)⁻¹ *ᵥ (v none • sourceColumn H) at J
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (actual_resolvent_det H h x G)),
    one_mulVec,mulVec_smul] at J
  exact J

#print axioms actual_resolvent_det
#print axioms actual_original_resolvent_vector
end AdS5CFT4.SUSY.FiniteSchur

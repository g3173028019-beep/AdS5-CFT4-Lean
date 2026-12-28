import AdS5CFT4.SUSY.FiniteSchurUnitaryFrame
/-! Transfer the exact normalized simple eigenvalue back to the
original arbitrary Hermitian finite physical frame. The selected
seed overlap is literally preserved by the unitary spectral
diagonalization of its complementary packet. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma seedLift_vec_none(U:Matrix I I ℂ)(v:Option I→ℂ):(seedLift U *ᵥ v) none=v none:=by
  simp [Matrix.mulVec,dotProduct,seedLift,Fintype.sum_option]
lemma normVecSq_dot(v:Option I→ℂ):((normVecSq v:ℝ):ℂ)=star v ⬝ᵥ v:=by
  simp [normVecSq,dotProduct,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Complex.star_def]
theorem actual_W_norm(H:HMat I)(h:H.IsHermitian)(v:Option I→ℂ):
    normVecSq (W H h *ᵥ v)=normVecSq v:=by
  have E:star (W H h *ᵥ v) ⬝ᵥ (W H h *ᵥ v)=star v ⬝ᵥ v:=by
    rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,←Matrix.star_eq_conjTranspose,W_left,one_mulVec]
  rw [←normVecSq_dot,←normVecSq_dot] at E
  exact_mod_cast E

lemma W_rotated(H:HMat I)(h:H.IsHermitian):W H h*rotated H h=H*W H h:=by
  unfold rotated
  rw [←mul_assoc,←mul_assoc,W_right,one_mul]
lemma starW_H(H:HMat I)(h:H.IsHermitian):star (W H h)*H=rotated H h*star (W H h):=by
  unfold rotated
  rw [mul_assoc,W_right,mul_one]

theorem actual_finite_hermitian_isolation(H:HMat I)(h:H.IsHermitian)(g:ℝ)(hg:0<g)
    (hc:∀i,g≤|seedEnergy H-compE H h i|)
    (hB:∑i,couplingWeight (measuredCoupling H h) i≤g^2/16):
    ∃x:ℝ,∃v:Option I→ℂ,
      x∈window (seedEnergy H) g∧|x-seedEnergy H|≤g/8∧normVecSq v=1∧
      H *ᵥ v=(x:ℂ) • v∧49/53≤Complex.normSq (v none)∧
      ∀y:ℝ,y∈window (seedEnergy H) g→∀u:Option I→ℂ,u≠0→H *ᵥ u=(y:ℂ) • u→
        y=x∧∃k:ℂ,u=k • v:=by
  let a:=seedEnergy H
  let c:=compE H h
  let b:=measuredCoupling H h
  obtain ⟨x,hx,hint,hn,he,hweight,huniq⟩:=actual_isolated_hermitian_packet a g hg c b hc hB
  let z:=normalized c b x
  let v:=W H h *ᵥ z
  have heq:rotated H h *ᵥ z=(x:ℂ) • z:=by rw [actual_rotated_packet];exact he
  have hv:H *ᵥ v=(x:ℂ) • v:=by
    unfold v
    rw [mulVec_mulVec,←W_rotated,←mulVec_mulVec,heq,mulVec_smul]
  refine ⟨x,v,hx,hint,?_,hv,?_,?_⟩
  · rw [show v=W H h *ᵥ z from rfl,actual_W_norm]
    exact hn
  · rw [show v=W H h *ᵥ z from rfl,W,seedLift_vec_none]
    exact hweight
  · intro y hy u hu heu
    let r:=star (W H h) *ᵥ u
    have E:W H h *ᵥ r=u:=by unfold r;rw [mulVec_mulVec,W_right,one_mulVec]
    have hr:r≠0:=by
      intro J
      apply hu
      rw [J,mulVec_zero] at E
      exact E.symm
    have hre:rotated H h *ᵥ r=(y:ℂ) • r:=by
      unfold r
      rw [mulVec_mulVec,←starW_H,←mulVec_mulVec,heu,mulVec_smul]
    have T:packet a c b *ᵥ r=(y:ℂ) • r:=by rw [←actual_rotated_packet H h];exact hre
    obtain ⟨Eyx,Er⟩:=huniq y hy r hr T
    subst y
    refine ⟨rfl,⟨r none*(Real.sqrt (1+tailSq c b x):ℂ),?_⟩⟩
    rw [←E,Er,Matrix.mulVec_smul]
    unfold v z normalized
    rw [Matrix.mulVec_smul,smul_smul]
    have J:(Real.sqrt (1+tailSq c b x):ℂ)≠0:=by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by linarith [tailSq_nonneg c b x])
    rw [mul_assoc,mul_inv_cancel₀ J,mul_one]
    simp [rootVec]

#print axioms actual_W_norm
#print axioms actual_finite_hermitian_isolation
end AdS5CFT4.SUSY.FiniteSchur

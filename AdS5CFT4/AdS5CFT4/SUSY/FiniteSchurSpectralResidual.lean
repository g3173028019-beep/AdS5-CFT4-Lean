import AdS5CFT4.SUSY.FiniteSchurPhysicalRead
/-! A genuine normalized physical trial vector with small Hermitian
matrix residual must lie near an actual spectral value. The
estimate is derived in the actual full unitary eigenbasis, so it
does not require following the complementary eigenvector chart. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma unitary_normVecSq(U:HMat I)(hU:star U*U=1)(v:Option I→ℂ):
    normVecSq (U *ᵥ v)=normVecSq v:=by
  have H:star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)=star v ⬝ᵥ v:=by
    rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,←Matrix.star_eq_conjTranspose,hU,one_mulVec]
  rw [←normVecSq_dot,←normVecSq_dot] at H
  exact_mod_cast H

theorem actual_residual_near_spectrum(H:HMat I)(h:H.IsHermitian)(v:Option I→ℂ)(hv:normVecSq v=1)
    (x ε:ℝ)(hε:0<ε)(hr:normVecSq (H *ᵥ v-(x:ℂ) • v)<ε^2):
    ∃i:Option I,|h.eigenvalues i-x|<ε:=by
  let U:HMat I:=h.eigenvectorUnitary
  have Uleft:star U*U=1:=Unitary.coe_star_mul_self h.eigenvectorUnitary
  have Uright:U*star U=1:=by
    have J:=Unitary.coe_mul_star_self h.eigenvectorUnitary
    rw [Unitary.coe_star] at J
    exact J
  let y:=star U *ᵥ v
  have hy:normVecSq y=1:=by
    unfold y
    rw [unitary_normVecSq _ (by rw [star_star,Uright]),hv]
  have Uy:U *ᵥ y=v:=by unfold y;rw [mulVec_mulVec,Uright,one_mulVec]
  have D:star U*H*U=Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ)):=by
    simpa only [U,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Unitary.conjStarAlgAut_star_apply] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  have E:star U *ᵥ (H *ᵥ v)=Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ)) *ᵥ y:=by
    rw [←D,←mulVec_mulVec,Uy,←mulVec_mulVec]
  let r:=star U *ᵥ (H *ᵥ v-(x:ℂ) • v)
  have R(i:Option I):r i=((h.eigenvalues i:ℂ)-(x:ℂ))*y i:=by
    unfold r
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,E]
    simp only [Pi.sub_apply,Pi.smul_apply,Matrix.mulVec_diagonal,smul_eq_mul,y,sub_mul]
  have Hr:normVecSq r<ε^2:=by
    unfold r
    rw [unitary_normVecSq _ (by rw [star_star,Uright])]
    exact hr
  by_contra J
  push_neg at J
  have L:ε^2≤normVecSq r:=by
    calc
      _=ε^2*normVecSq y:=by rw [hy,mul_one]
      _=∑i,ε^2*Complex.normSq (y i):=by simp only [normVecSq,Finset.mul_sum]
      _≤normVecSq r:=by
        unfold normVecSq
        apply Finset.sum_le_sum
        intro i _
        rw [R,Complex.normSq_mul,←Complex.ofReal_sub,Complex.normSq_ofReal,←pow_two,←sq_abs (h.eigenvalues i-x)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le (J i) _) (Complex.normSq_nonneg _)
  exact (not_lt_of_ge L) Hr

lemma eigenvector_nonzero(H:HMat I)(h:H.IsHermitian)(i:Option I):⇑(h.eigenvectorBasis i)≠(0:Option I→ℂ):=by
  intro E
  have J: h.eigenvectorBasis i=0:=by
    apply PiLp.ext
    exact congrFun E
  exact h.eigenvectorBasis.toBasis.ne_zero i J

theorem actual_isolated_residual_tracking(H:HMat I)(h:H.IsHermitian)(g:ℝ)(hg:0<g)
    (hc:∀i,g≤|seedEnergy H-compE H h i|)
    (hB:∑i,couplingWeight (measuredCoupling H h) i≤g^2/16):
    ∃e:ℝ, e∈window (seedEnergy H) g∧
      ∀x ε:ℝ,0<ε→ε≤g/4→|x-seedEnergy H|≤g/4→∀v:Option I→ℂ,normVecSq v=1→
      normVecSq (H *ᵥ v-(x:ℂ) • v)<ε^2→|x-e|<ε:=by
  obtain ⟨e,v,he,hint,hn,hv,hs,huniq⟩:=actual_finite_hermitian_isolation H h g hg hc hB
  refine ⟨e,he,?_⟩
  intro x ε hε hεg hx u hu hr
  obtain ⟨i,hi⟩:=actual_residual_near_spectrum H h u hu x ε hε hr
  have Win:h.eigenvalues i∈window (seedEnergy H) g:=by
    have E:=abs_sub_le (h.eigenvalues i) x (seedEnergy H)
    have F:|h.eigenvalues i-seedEnergy H|≤g/2:=by linarith
    obtain ⟨L,R⟩:=abs_le.mp F
    exact ⟨by linarith,by linarith⟩
  have eig:H *ᵥ ⇑(h.eigenvectorBasis i)=(h.eigenvalues i:ℂ) • ⇑(h.eigenvectorBasis i):=by
    funext j
    have E:=congrFun (h.mulVec_eigenvectorBasis i) j
    change (H *ᵥ ⇑(h.eigenvectorBasis i)) j=(h.eigenvalues i:ℝ) • (h.eigenvectorBasis i) j at E
    change (H *ᵥ ⇑(h.eigenvectorBasis i)) j=(h.eigenvalues i:ℂ)*(h.eigenvectorBasis i) j
    simpa only [Complex.real_smul] using E
  have J: h.eigenvalues i=e:=(huniq _ Win _ (eigenvector_nonzero H h i) eig).1
  rw [J,abs_sub_comm] at hi
  exact hi

#print axioms actual_residual_near_spectrum
#print axioms actual_isolated_residual_tracking
end AdS5CFT4.SUSY.FiniteSchur

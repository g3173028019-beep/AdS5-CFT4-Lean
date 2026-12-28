import AdS5CFT4.Perturbative.TorusC111TripleDerivative
/-! Exact absolute sum of individual actual complex-structure
Laplacians. Momentum conservation rotates the three identical
pair sums. This theorem is explicitly not yet differentiation
of the infinite worldsheet graph. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex Real
open scoped UpperHalfPlane

def rotatePair:Labels×Labels≃Labels×Labels where
  toFun k:=(k.2,thirdLabel k.1 k.2)
  invFun k:=(thirdLabel k.1 k.2,k.1)
  left_inv k:=by
    rcases k with ⟨p,q⟩
    apply Prod.ext <;> simp [thirdLabel] <;> abel
  right_inv k:=by
    rcases k with ⟨p,q⟩
    apply Prod.ext <;> simp [thirdLabel] <;> abel

theorem third_raw(z:ℍ)(p q:Labels):
    rawMomentum z p+rawMomentum z q+rawMomentum z (thirdLabel p q)=0:=by
  rw [thirdLabel,raw_neg,raw_add,add_neg_cancel]

theorem keptPair_regular(z:ℍ)(p q:Labels)(h:thirdLabel p q≠0):
    keptPair z (p,q)=rawPair z (p,q):=by
  have N:q≠ -p:=by
    intro E
    apply h
    simp [thirdLabel,E]
  simp [keptPair,N]

theorem kept_zero_left(z:ℍ)(p:Labels):keptPair z (0,p)=0:=by
  unfold keptPair
  split_ifs
  · rfl
  · simp [rawPair,raw_zero,pairTerm,momentumDot,momentumNorm2]

theorem kept_zero_right(z:ℍ)(p:Labels):keptPair z (p,0)=0:=by
  unfold keptPair
  split_ifs
  · rfl
  · simp [rawPair,raw_zero,pairTerm,momentumDot,momentumNorm2]

theorem kept_anti(z:ℍ)(p:Labels):keptPair z (p,-p)=0:=by simp [keptPair]

theorem degenerate_kept(z:ℍ)(p q:Labels)(H:¬regularPair p q):
    keptPair z (p,q)+keptPair z (q,thirdLabel p q)+keptPair z (thirdLabel p q,p)=0:=by
  by_cases hp:p=0
  · subst p
    simp [thirdLabel,kept_zero_left,kept_zero_right,kept_anti]
  by_cases hq:q=0
  · subst q
    simp [thirdLabel,kept_zero_left,kept_zero_right,←kept_anti z (-p)]
  have ht:thirdLabel p q=0:=by
    by_contra D
    exact H ⟨hp,hq,D⟩
  have E:q= -p:=by
    have S:p+q=0:=neg_eq_zero.mp ht
    exact eq_neg_of_add_eq_zero_right S
  rw [ht,E,kept_anti,kept_zero_left,kept_zero_right]
  ring

theorem term_laplacian_pair(z:ℍ)(p q:Labels):
    hyperLaplacian (tripleXY p q) z.re z.im=
      2*(z.im/Real.pi)^3*(keptPair z (p,q)+keptPair z (q,thirdLabel p q)+
        keptPair z (thirdLabel p q,p)):=by
  by_cases R:regularPair p q
  · have H:=regular_triple_laplace z p q R
    rw [H,lapsePair_eq z p q _ R.1 R.2.1 R.2.2,
      lapsePair_eq z q _ p R.2.1 R.2.2 R.1,
      lapsePair_eq z _ p q R.2.2 R.1 R.2.1]
    have h1:thirdLabel q (thirdLabel p q)=p:=by unfold thirdLabel;abel
    have h2:thirdLabel (thirdLabel p q) p=q:=by unfold thirdLabel;abel
    have A:p≠0:=R.1
    have B:q≠0:=R.2.1
    have A1:thirdLabel q (thirdLabel p q)≠0:=by rw [h1];exact A
    have B1:thirdLabel (thirdLabel p q) p≠0:=by rw [h2];exact B
    rw [keptPair_regular z p q R.2.2,keptPair_regular z q _ A1,
      keptPair_regular z _ p B1]
    unfold rawPair
    have E:=triangle_gradient_pair _ _ _ (third_raw z p q)
      (raw_nonzero z p R.1) (raw_nonzero z q R.2.1) (raw_nonzero z _ R.2.2)
    have K:∀a b:ℝ,(z.im/Real.pi)^3*a/b=(z.im/Real.pi)^3*(a/b):=by intro a b;ring
    simp only [K,←mul_add,E]
    ring
  · rw [degenerate_kept z p q R]
    simp [hyperLaplacian,tripleXY,R]

def laplaceSummand(z:ℍ)(p:Labels×Labels):ℝ:=
  hyperLaplacian (tripleXY p.1 p.2) z.re z.im

theorem laplaceSummand_eq(z:ℍ)(p:Labels×Labels):
    laplaceSummand z p=2*(z.im/Real.pi)^3*
      (keptPair z p+keptPair z (rotatePair p)+keptPair z (rotatePair (rotatePair p))):=by
  rcases p with ⟨p,q⟩
  change hyperLaplacian (tripleXY p q) z.re z.im=
    2*(z.im/Real.pi)^3*(keptPair z (p,q)+keptPair z (q,thirdLabel p q)+
      keptPair z (thirdLabel p q,thirdLabel q (thirdLabel p q)))
  rw [show thirdLabel q (thirdLabel p q)=p by unfold thirdLabel;abel]
  exact term_laplacian_pair z p q

#print axioms term_laplacian_pair
#print axioms laplaceSummand_eq
end AdS5CFT4.Perturbative.Torus

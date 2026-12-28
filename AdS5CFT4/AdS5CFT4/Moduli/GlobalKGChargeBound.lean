import AdS5CFT4.Moduli.GlobalKGAngularGeometry
/-! Genuine Hopf rotation charge on four Cartesian scalar polynomials.
The Gaussian Fischer adjoint already verified for arbitrary finite
coordinate labels gives the sharp two-plane angular-charge bound
|q|≤l on every nonzero homogeneous charge eigenpolynomial. In
particular the bound is not assumed from the expected SO(4) weights. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.Angular
open MvPolynomial Finset Complex
open scoped BigOperators ComplexConjugate
open AdS5CFT4.Protected Gaussian
open AdS5CFT4.Perturbative
open AdS4CFT3.AngularCasimir (planeRotation flatLaplacian)

private theorem inner_C_right(c:ℂ)(p q:P):
    Gaussian.inner p (C c*q)=c*Gaussian.inner p q:=by
  rw [inner_coeff,inner_coeff,mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [coeff_C_mul]
  ring
private theorem inner_C_left(c:ℂ)(p q:P):
    Gaussian.inner (C c*p) q=conj c*Gaussian.inner p q:=by
  calc
    Gaussian.inner (C c*p) q=conj (Gaussian.inner q (C c*p)):=(BargmannTransport.inner_conj q _).symm
    _=_:=by rw [inner_C_right,map_mul,BargmannTransport.inner_conj]
private theorem actual_adjoint_right(i:Axis)(p q:P):
    Gaussian.inner p (X i*q)=Gaussian.inner (pderiv i p) q:=by
  calc
    _=conj (Gaussian.inner (X i*q) p):=(BargmannTransport.inner_conj _ _).symm
    _=_:=by rw [BargmannTransport.actual_adjoint,BargmannTransport.inner_conj]

def fNorm(p:P):ℝ:=(Gaussian.inner p p).re
lemma fNorm_nonneg(p:P):0≤fNorm p:=by
  unfold fNorm
  rw [inner_norm,Complex.ofReal_re]
  exact sum_nonneg (fun _ _=>by positivity)

theorem pair_bound(p q:P):
    -(fNorm p+fNorm q)≤2*(Gaussian.inner p q).im ∧ 2*(Gaussian.inner p q).im≤fNorm p+fNorm q:=by
  have a:=fNorm_nonneg (p+C I*q)
  have b:=fNorm_nonneg (p+C (-I)*q)
  unfold fNorm at a b ⊢
  simp only [BargmannTransport.inner_add_left,BargmannTransport.inner_add_right,inner_C_left,inner_C_right] at a b
  have e:Gaussian.inner q p=conj (Gaussian.inner p q):=(BargmannTransport.inner_conj p q).symm
  rw [e] at a b
  simp [Complex.mul_re,Complex.mul_im] at a b
  constructor <;>linarith

def chargeOp(p:P):P:=C (-I)*(planeRotation 0 1 p+planeRotation 2 3 p)
theorem charge_read(p:P):
    (Gaussian.inner p (chargeOp p)).re=2*((Gaussian.inner (pderiv 0 p) (pderiv 1 p)).im+
      (Gaussian.inner (pderiv 2 p) (pderiv 3 p)).im):=by
  unfold chargeOp planeRotation
  simp only [inner_C_right,BargmannTransport.inner_add_right,BargmannTransport.inner_sub_right,actual_adjoint_right]
  rw [←BargmannTransport.inner_conj (pderiv 0 p) (pderiv 1 p),←BargmannTransport.inner_conj (pderiv 2 p) (pderiv 3 p)]
  simp [Complex.mul_re,Complex.add_im,Complex.sub_im]
  ring
theorem homogeneous_norm(l:ℕ)(p:P)(hp:p.IsHomogeneous l):
    (∑i:Axis,fNorm (pderiv i p))=l*fNorm p:=by
  have e:Gaussian.inner p (∑i:Axis,X i*pderiv i p)=Gaussian.inner p (l • p):=congrArg (Gaussian.inner p) hp.sum_X_mul_pderiv
  rw [BargmannTransport.inner_sum_right] at e
  simp_rw [actual_adjoint_right] at e
  have n:l • p=C (l:ℂ)*p:=by simp [nsmul_eq_mul]
  rw [n,inner_C_right] at e
  have h:=congrArg Complex.re e
  simpa [fNorm,Complex.mul_re] using h

theorem actual_charge_bound(l:ℕ)(p:P)(hp:p.IsHomogeneous l)(pn:p≠0)(q:ℝ)
    (eig:chargeOp p=C (q:ℂ)*p):-(l:ℝ)≤q ∧ q≤l:=by
  have h:=charge_read p
  rw [eig,inner_C_right] at h
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have e:=homogeneous_norm l p hp
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at e
  change fNorm (pderiv 0 p)+(fNorm (pderiv 1 p)+(fNorm (pderiv 2 p)+fNorm (pderiv 3 p)))=
    (l:ℝ)*fNorm p at e
  have a:=pair_bound (pderiv 0 p) (pderiv 1 p)
  have b:=pair_bound (pderiv 2 p) (pderiv 3 p)
  have pos:0<fNorm p:=self_pos p pn
  have H:q*fNorm p=2*((Gaussian.inner (pderiv 0 p) (pderiv 1 p)).im+
      (Gaussian.inner (pderiv 2 p) (pderiv 3 p)).im):=h
  have low:-(l:ℝ)*fNorm p≤q*fNorm p:=by linarith [a.1,b.1,e,H]
  have high:q*fNorm p≤(l:ℝ)*fNorm p:=by linarith [a.2,b.2,e,H]
  exact ⟨le_of_mul_le_mul_right low pos,le_of_mul_le_mul_right high pos⟩

#print axioms pair_bound
#print axioms homogeneous_norm
#print axioms actual_charge_bound
end AdS5CFT4.Moduli.GlobalKG.Angular

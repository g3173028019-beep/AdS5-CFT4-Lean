import AdS5CFT4.Moduli.GlobalKGRotationGeometry
import AdS5CFT4.Moduli.EqualRHopfGeometry
import AdS5CFT4.Protected.S5SpectralGeodesicLap
/-! Physical equal-charge S5 Hopf generator. Reuse the exact Fischer
adjoint and the generic real-polynomial chain rule used in the
independent S3 rotation argument, now with all three real planes.
The charge bound is derived on actual homogeneous harmonics, and
the chemical normalization comes from the original metric twist. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open MvPolynomial Finset Complex Real
open scoped BigOperators ComplexConjugate
open AdS5CFT4.Protected Gaussian
open AdS5CFT4.Perturbative
open AdS4CFT3.AngularCasimir (planeRotation flatLaplacian)

abbrev Axis:=Fin 6
abbrev P:=MvPolynomial Axis ℂ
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

def chargeOp(p:P):P:=C (-I)*(planeRotation 0 1 p+planeRotation 2 3 p+planeRotation 4 5 p)
theorem charge_read(p:P):
    (Gaussian.inner p (chargeOp p)).re=2*((Gaussian.inner (pderiv 0 p) (pderiv 1 p)).im+
      (Gaussian.inner (pderiv 2 p) (pderiv 3 p)).im+(Gaussian.inner (pderiv 4 p) (pderiv 5 p)).im):=by
  unfold chargeOp planeRotation
  simp only [inner_C_right,BargmannTransport.inner_add_right,BargmannTransport.inner_sub_right,actual_adjoint_right]
  rw [←BargmannTransport.inner_conj (pderiv 0 p) (pderiv 1 p),←BargmannTransport.inner_conj (pderiv 2 p) (pderiv 3 p),←BargmannTransport.inner_conj (pderiv 4 p) (pderiv 5 p)]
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
  change fNorm (pderiv 0 p)+(fNorm (pderiv 1 p)+(fNorm (pderiv 2 p)+(fNorm (pderiv 3 p)+(fNorm (pderiv 4 p)+fNorm (pderiv 5 p)))))=
    (l:ℝ)*fNorm p at e
  have a:=pair_bound (pderiv 0 p) (pderiv 1 p)
  have b:=pair_bound (pderiv 2 p) (pderiv 3 p)
  have c:=pair_bound (pderiv 4 p) (pderiv 5 p)
  have pos:0<fNorm p:=self_pos p pn
  have H:q*fNorm p=2*((Gaussian.inner (pderiv 0 p) (pderiv 1 p)).im+
      (Gaussian.inner (pderiv 2 p) (pderiv 3 p)).im+(Gaussian.inner (pderiv 4 p) (pderiv 5 p)).im):=h
  have low:-(l:ℝ)*fNorm p≤q*fNorm p:=by linarith [a.1,b.1,c.1,e,H]
  have high:q*fNorm p≤(l:ℝ)*fNorm p:=by linarith [a.2,b.2,c.2,e,H]
  exact ⟨le_of_mul_le_mul_right low pos,le_of_mul_le_mul_right high pos⟩

def rotate (x:V)(t:ℝ):V:=Real.cos t • x+Real.sin t • complexJ x
def castV(x:V):Axis→ℂ:=fun i=>(x i:ℂ)
def evalReal(p:P)(x:V):ℂ:=eval (castV x) p
theorem rotate_zero(x:V):rotate x 0=x:=by funext i;simp [rotate]
theorem actual_hopf_velocity(x:V)(t:ℝ):∀i:Axis,
    HasDerivAt (fun r=>rotate x r i) (complexJ (rotate x t) i) t:=by
  intro i
  have h:=((Real.hasDerivAt_cos t).mul_const (x i)).fun_add
    ((Real.hasDerivAt_sin t).mul_const (complexJ x i))
  apply h.congr_deriv
  fin_cases i <;> simp [rotate,complexJ,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;>ring
lemma derivative_read(p:P)(x:V):
    (∑i:Axis,evalReal (pderiv i p) x*(complexJ x i:ℂ))=I*evalReal (chargeOp p) x:=by
  unfold chargeOp planeRotation evalReal castV
  simp [map_mul,map_add,map_sub,eval_C,eval_X,Fin.sum_univ_succ,complexJ]
  ring_nf
  simp [I_sq]
  ring
theorem physical_hopf_charge(p:P)(x:V)(t:ℝ):
    HasDerivAt (fun r=>evalReal p (rotate x r)) (I*evalReal (chargeOp p) (rotate x t)) t:=by
  have h:=GlobalKG.Angular.generic_polynomial_chain p (fun r=>castV (rotate x r))
    (fun r=>castV (complexJ (rotate x r))) t
    (fun i=>(actual_hopf_velocity x t i).ofReal_comp)
  exact h.congr_deriv (derivative_read p (rotate x t))
theorem physical_charge_eigenwave(p:P)(m:ℝ)(eig:chargeOp p=C (m:ℂ)*p)(x:V)(t:ℝ):
    HasDerivAt (fun r=>evalReal p (rotate x r)) (I*(m:ℂ)*evalReal p (rotate x t)) t:=by
  have h:=physical_hopf_charge p x t
  rw [eig] at h
  simpa [evalReal,map_mul,eval_C,mul_assoc] using h

/-- True double rotation derivative, every real parameter. -/
theorem physical_charge_second(p:P)(m:ℝ)(eig:chargeOp p=C (m:ℂ)*p)(x:V)(t:ℝ):
    HasDerivAt (deriv (fun r=>evalReal p (rotate x r))) (-(m:ℂ)^2*evalReal p (rotate x t)) t:=by
  have e:deriv (fun r=>evalReal p (rotate x r))=
      fun r=>I*(m:ℂ)*evalReal p (rotate x r):=by
    funext r;exact (physical_charge_eigenwave p m eig x r).deriv
  rw [e]
  apply ((physical_charge_eigenwave p m eig x t).const_mul (I*(m:ℂ))).congr_deriv
  calc
    _=I^2*((m:ℂ)^2*evalReal p (rotate x t)):=by ring
    _=_:=by rw [I_sq];ring

#print axioms actual_charge_bound
#print axioms physical_hopf_charge
#print axioms physical_charge_second
end AdS5CFT4.Moduli.EqualR.HopfWave

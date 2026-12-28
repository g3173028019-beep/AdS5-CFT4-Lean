import AdS5CFT4.Protected.MixedKKExchangeTensor
import AdS5CFT4.Perturbative.BargmannTransport
/-! Recovery reconstruction of the literal Gaussian Fischer covector.
The six complex coordinates are independent measured Gaussian variables;
the conjugate of the actual harmonic slot pairs with every degree-p
test. The derivative formula is derived by creation adjoint, Euler's
identity, and induction on degree. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange
open RoundFive KK.Polarization MvPolynomial Finset MeasureTheory
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
def bar(v:Six):Six:=fun i=>conj (v i)
lemma scale_left(c:ℂ)(F G:P):Gaussian.inner (C c*F) G=conj c*Gaussian.inner F G:=by
 unfold Gaussian.inner;simp only [map_mul,eval_C]
 simp_rw [mul_assoc]
 rw [integral_const_mul]
lemma scale_right(c:ℂ)(F G:P):Gaussian.inner F (C c*G)=c*Gaussian.inner F G:=by
 unfold Gaussian.inner;simp only [map_mul,eval_C]
 simp_rw [show ∀a b:ℂ,a*(c*b)=c*(a*b) by intros;ring]
 rw [integral_const_mul]
lemma adj_lin(v:Six)(F G:P):Gaussian.inner (lin (bar v)*F) G=Gaussian.inner F (dir v G):=by
 rw [lin,sum_mul,inner_sum_left,ddir,inner_sum_right]
 apply sum_congr rfl;intro i _
 rw [mul_assoc,scale_left,actual_adjoint,←C_mul',scale_right]
 simp [bar]
lemma lap_adj(F G:P):Gaussian.inner (radiusSq*F) G=Gaussian.inner F (lap G):=by
 rw [radiusSq,sum_mul,inner_sum_left,dlap,inner_sum_right]
 apply sum_congr rfl;intro i _
 rw [pow_two,mul_assoc,actual_adjoint,actual_adjoint]
lemma dir_hom(n:ℕ)(v:Six)(f:P)(hf:f.IsHomogeneous n):(dir v f).IsHomogeneous (n-1):=by
 rw [ddir];apply IsHomogeneous.sum;intro i _
 rw [←C_mul'];exact hf.pderiv.C_mul _
lemma lap_hom(n:ℕ)(f:P)(hf:f.IsHomogeneous (n+2)):(lap f).IsHomogeneous n:=by
 rw [dlap];apply IsHomogeneous.sum;intro i _
 simpa using (hf.pderiv (i:=i)).pderiv (i:=i)
lemma dir_euler(n:ℕ)(v:Six)(f:P)(hf:f.IsHomogeneous n):
 eval v (dir v f)=(n:ℂ)*eval v f:=by
 have e:=congrArg (eval v) hf.sum_X_mul_pderiv
 rw [ddir,map_sum]
 change eval v (∑i:Axis,X i*pderiv i f)=eval v (n • f) at e
 rw [map_sum,map_nsmul] at e
 simp only [map_mul,eval_X,nsmul_eq_mul,map_natCast,Algebra.smul_def,MvPolynomial.algebraMap_eq,eval_C] at e ⊢
 exact e
theorem reproduce (n:ℕ)(v:Six)(f:P)(hf:f.IsHomogeneous n):
 Gaussian.inner (lin (bar v)^n) f=(n.factorial:ℂ)*eval v f:=by
 induction n generalizing f with
 | zero =>
   rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hf
   rw [hf]
   simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,eval_C]
   unfold Gaussian.inner;simp
 | succ n ih =>
   rw [pow_succ',adj_lin,ih _ (by simpa using dir_hom (n+1) v f hf),dir_euler _ _ _ hf,Nat.factorial_succ]
   push_cast;ring
lemma barScalar(v u:Six):scalar (bar v) (bar u)=conj (scalar v u):=by simp [bar,scalar]
lemma barCoeff(n:ℕ)(u v:Six):conj (aCoeff n (bar u) (bar v))=aCoeff n u v:=by simp [aCoeff,barScalar,map_ofNat]
/-- All homogeneous tests in the original measured six-coordinate
Hilbert product; no trace or harmonic completeness is postulated. -/
theorem original_metric(n:ℕ)(u v:Six)(f:P)(hf:f.IsHomogeneous (n+2)):
 Gaussian.inner (slot n (bar u) (bar v)) f=((n+2).factorial:ℂ)*projectedDual n u v f:=by
 rw [slot,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,scale_left,barCoeff,mark,adj_lin,lap_adj,
   reproduce (n+1) v _ (by simpa using dir_hom (n+2) u f hf),reproduce n v _ (lap_hom n f hf),dual_read]
 simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
 unfold aCoeff
 have h:(n:ℂ)+2≠0:=by exact_mod_cast (show n+2≠0 by omega)
 have j:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
 field_simp [h,j];ring
theorem physical_sewing(n:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 Gaussian.inner (slot n (bar u) (bar v)) (slot n w z)=
 ((n+2).factorial:ℂ)*exchangeTensor n u v w z:=by
 have hom: (slot n w z).IsHomogeneous (n+2):=by
  unfold slot mark
  apply IsHomogeneous.sub
  · have h:=(lin_hom w).mul ((lin_hom z).pow (n+1));convert h using 1 <;>omega
  · have h:=radiusSq_hom.mul ((lin_hom z).pow n)
    exact (show (radiusSq*lin z^n).IsHomogeneous (n+2) by convert h using 1 <;>omega).C_mul _
 rw [original_metric _ _ _ _ hom]
 change _*projectedDual n u v (shellSlot n w z)=_
 rw [inverse_metric n u v w z hv hz]
end AdS5CFT4.Protected.MixedExchange
#print axioms AdS5CFT4.Protected.MixedExchange.physical_sewing

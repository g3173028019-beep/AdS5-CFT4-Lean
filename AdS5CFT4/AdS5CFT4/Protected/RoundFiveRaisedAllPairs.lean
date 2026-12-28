import AdS5CFT4.Protected.RoundFiveRaisedPair

/-! Arbitrary surplus even degree paired against a genuine homogeneous
harmonic on S⁵. The finite recurrence is the physical repeated trace
contraction; the already checked one-Laplacian leaf is its first case.
Needed for every pp→4 cubic source, p≥3. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.GeneralMoment
open KK.Polarization RoundFive MvPolynomial Finset MeasureTheory Real MixedExchange
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate

lemma iter_hom(m k:ℕ)(G:P)(H:G.IsHomogeneous (m+2*k)):(lapIter k G).IsHomogeneous m:=by
 induction k generalizing G with
 | zero=>simpa [lapIter] using H
 | succ k IH=>
  rw [lapIter_succ]
  apply IH
  exact lap_hom (m+2*k) G (by convert H using 1 <;>omega)

lemma iter_deriv(k:ℕ)(i:Axis)(G:P):lapIter k (pderiv i G)=pderiv i (lapIter k G):=by
 induction k generalizing G with
 | zero=>rfl
 | succ k IH=>rw [lapIter_succ,lapIter_succ,lap_comm_deriv,IH]

def contractionCoeff(m k:ℕ):ℂ:=(2:ℂ)^m*((m+k).factorial:ℂ)/(k.factorial:ℂ)

lemma coefficient_recur(m k:ℕ):
 contractionCoeff (m+1) (k+1)=contractionCoeff (m+1) k+2*((m:ℂ)+1)*contractionCoeff m (k+1):=by
 unfold contractionCoeff
 rw [show m+1+(k+1)=m+k+2 by omega,show m+1+k=m+k+1 by omega,show m+(k+1)=m+k+1 by omega,
  Nat.factorial_succ (m+k+1),Nat.factorial_succ k,pow_succ (2:ℂ) m]
 push_cast
 have H:(k.factorial:ℂ)≠0:=by positivity
 have J:((k:ℂ)+1)≠0:=by exact_mod_cast (show k+1≠0 by omega)
 field_simp [H,J];ring

lemma contraction_constant(k:ℕ)(F G:P)(HF:F.IsHomogeneous 0)(HG:G.IsHomogeneous (2*k)):
 lapMoment k (conjPoly F*G)=contractionCoeff 0 k*Gaussian.inner F (lapIter k G):=by
 have H:(lapIter k G).IsHomogeneous 0:=iter_hom 0 k G (by simpa using HG)
 rw [const_hom F HF]
 have E:conjPoly (C (F.coeff 0):P)=C (conj (F.coeff 0)):=by simp [conjPoly]
 rw [E,C_mul',map_smul]
 unfold lapMoment
 change conj (F.coeff 0)*aeval (fun _:Axis=>(0:ℂ)) (lapIter k G)=_
 rw [const_hom _ H]
 simp only [aeval_C,Algebra.algebraMap_self_apply]
 have K:(k.factorial:ℂ)≠0:=by positivity
 rw [contractionCoeff,zero_add,pow_zero,one_mul,div_self K,one_mul]
 rw [←lapMoment_const]
 simp [lapMoment_zero,conjPoly]

/-- True repeated contraction with k additional traces, all finite degrees. -/
theorem raised_contraction_all(m k:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+2*k))(L:lap F=0):
 lapMoment (m+k) (conjPoly F*G)=contractionCoeff m k*Gaussian.inner F (lapIter k G):=by
 induction k generalizing m F G with
 | zero=>
  simpa [contractionCoeff,lapIter] using equal_contraction m F G HF (by simpa using HG) L
 | succ k IHk=>
  induction m generalizing F G with
  | zero=>simpa using contraction_constant (k+1) F G HF (by simpa using HG)
  | succ m IHm=>
   rw [show (m+1)+(k+1)=(m+1+k)+1 by omega,lapMoment_succ,lap_mul,conj_lap,L,map_zero,zero_mul,zero_add,map_add,lapMoment_two,map_sum]
   have A:=IHk (m+1) F (lap G) HF (lap_hom (m+1+2*k) G (by convert HG using 1 <;>omega)) L
   rw [A]
   have E(i:Axis):lapMoment (m+1+k) (pderiv i (conjPoly F)*pderiv i G)=
    contractionCoeff m (k+1)*Gaussian.inner (pderiv i F) (pderiv i (lapIter (k+1) G)):=by
    rw [conj_deriv,show m+1+k=m+(k+1) by omega]
    have D:lap (pderiv i F)=0:=by rw [lap_comm_deriv,L,map_zero]
    rw [IHm _ _ (by simpa using HF.pderiv (i:=i)) (by convert HG.pderiv (i:=i) using 1 <;>omega) D,iter_deriv]
   simp_rw [E,←mul_sum]
   rw [derivative_inner _ _ (m+1) HF,←lapIter_succ]
   push_cast
   rw [←show (contractionCoeff (m+1) k+2*((m:ℂ)+1)*contractionCoeff m (k+1))*Gaussian.inner F (lapIter (k+1) G)=
    contractionCoeff (m+1) k*Gaussian.inner F (lapIter (k+1) G)+2*(contractionCoeff m (k+1)*(((m:ℂ)+1)*Gaussian.inner F (lapIter (k+1) G))) by ring,
    ←coefficient_recur]

lemma raised_all_factor(m k:ℕ):factor (m+k)*contractionCoeff m k=(harmonicScale (m+k):ℂ)/((2:ℂ)^k*(k.factorial:ℂ)):=by
 unfold factor contractionCoeff harmonicScale
 push_cast
 have A:((m+k).factorial:ℂ)≠0:=by positivity
 have B:((m+k+2).factorial:ℂ)≠0:=by positivity
 have C:(k.factorial:ℂ)≠0:=by positivity
 rw [show (4:ℂ)^(m+k)=((2:ℂ)^(m+k))^2 by rw [←pow_mul,pow_mul'];norm_num,pow_add (2:ℂ) m k]
 field_simp [A,B,C,pow_ne_zero _ (by norm_num: (2:ℂ)≠0)] <;>ring

theorem measured_raised_all(m k:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+2*k))(L:lap F=0):
 (∫s:S,conj (eval (real6 s) F)*eval (real6 s) G ∂angular)=
 (harmonicScale (m+k):ℂ)/((2:ℂ)^k*(k.factorial:ℂ))*Gaussian.inner F (lapIter k G):=by
 have H:(conjPoly F*G).IsHomogeneous (2*(m+k)):=by convert (conj_hom F m HF).mul HG using 1 <;>omega
 have A:=real_moment (m+k) (conjPoly F*G) H
 rw [sphereI_read,raised_contraction_all m k F G HF HG L] at A
 simp only [map_mul,real_eval_conj] at A
 rw [A,←mul_assoc,raised_all_factor]

#print axioms raised_contraction_all
#print axioms measured_raised_all
end AdS5CFT4.Protected.RoundFive.GeneralMoment

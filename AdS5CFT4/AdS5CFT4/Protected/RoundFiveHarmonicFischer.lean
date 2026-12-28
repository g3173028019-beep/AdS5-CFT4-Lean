import AdS5CFT4.Protected.RoundFiveGeneralMoment
/-! Exact relation of the original round S⁵ Hermitian integral to
measured complex Fischer metric on homogeneous harmonic polynomials.
The proof uses the actual universal spherical Laplacian moment,
commuting partial derivatives and the original Gaussian creation
adjoint. Only one factor need be harmonic at equal degree. A hotter
degree on that factor has zero lower moment; the unequal +2 case
produces one actual extra Laplacian of the other factor. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.GeneralMoment
open KK.Polarization RoundFive MvPolynomial Finset
open MixedExchange AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
open MeasureTheory
def conjPoly:P→+*P:=MvPolynomial.map (starRingEnd ℂ)
lemma conj_deriv(F:P)(i:Axis):pderiv i (conjPoly F)=conjPoly (pderiv i F):=by
 unfold conjPoly;rw [pderiv_map]
lemma conj_lap(F:P):lap (conjPoly F)=conjPoly (lap F):=by
 rw [dlap,dlap,map_sum];simp_rw [conj_deriv]
lemma lap_comm_deriv(F:P)(i:Axis):lap (pderiv i F)=pderiv i (lap F):=by
 rw [dlap,dlap,map_sum]
 apply sum_congr rfl;intro j _
 rw [pderiv_comm j i F,pderiv_comm j i (pderiv j F)]
lemma conj_hom(F:P)(m:ℕ)(H:F.IsHomogeneous m):(conjPoly F).IsHomogeneous m:=H.map _
lemma atZero_hom(F:P){m:ℕ}(h:0<m)(H:F.IsHomogeneous m):MvPolynomial.aeval (fun _:Axis=>(0:ℂ)) F=0:=by
 rw [MvPolynomial.aeval_zero']
 exact H.coeff_eq_zero (d:=0) (by simpa using h.ne)
lemma lapMoment_succ(m:ℕ)(F:P):lapMoment (m+1) F=lapMoment m (lap F):=rfl
lemma lapMoment_zero(F:P):lapMoment 0 F=MvPolynomial.aeval (fun _:Axis=>(0:ℂ)) F:=rfl
lemma lapMoment_two(m:ℕ)(F:P):lapMoment m (2*F)=2*lapMoment m F:=by
 rw [show (2:P)=C (2:ℂ) from (map_ofNat C 2).symm,C_mul',map_smul,smul_eq_mul]
/-- A harmonic polynomial of degree greater than the number of
Laplacians cannot be fully contracted at the origin. The other
factor need not be homogeneous or harmonic. -/
theorem harmonic_high_zero(r m:ℕ)(F G:P)(h:r<m)(HF:F.IsHomogeneous m)(L:lap F=0):
 lapMoment r (conjPoly F*G)=0:=by
 induction r generalizing m F G with
 | zero=>rw [lapMoment_zero,map_mul,atZero_hom _ (by omega) (conj_hom F m HF),zero_mul]
 | succ r ih=>
   rw [lapMoment_succ,lap_mul,conj_lap,L,map_zero,zero_mul,zero_add,map_add,lapMoment_two,map_sum]
   have E:lapMoment r (conjPoly F*lap G)=0:=ih m F (lap G) (by omega) HF L
   rw [E,zero_add]
   apply mul_eq_zero_of_right;apply sum_eq_zero;intro i _
   rw [conj_deriv]
   have D:lap (pderiv i F)=0:=by rw [lap_comm_deriv,L,map_zero]
   exact ih (m-1) (pderiv i F) (pderiv i G) (by omega) (HF.pderiv (i:=i)) D
lemma derivative_inner(F G:P)(m:ℕ)(HF:F.IsHomogeneous m):
 (∑i:Axis,Gaussian.inner (pderiv i F) (pderiv i G))=(m:ℂ)*Gaussian.inner F G:=by
 calc
   _=Gaussian.inner (∑i:Axis,X i*pderiv i F) G:=by
     rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sum_left];simp_rw [actual_adjoint]
   _=_:=by rw [HF.sum_X_mul_pderiv,nsmul_eq_mul,show (m:P)=C (m:ℂ) by simp,scale_left];simp
lemma const_hom(F:P)(H:F.IsHomogeneous 0):F=C (F.coeff 0):=by
 rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at H
 exact H
lemma lapMoment_const(a b:ℂ):lapMoment 0 (conjPoly (C a)*C b)=Gaussian.inner (C a:P) (C b:P):=by
 rw [lapMoment_zero]
 unfold conjPoly
 by_cases h:a=0 <;>simp [Gaussian.inner_coeff,h,Gaussian.multiplicity]
/-- Real Cartesian Laplacian contractions of a homogeneous harmonic
factor and an arbitrary polynomial of the same degree give exactly
2^m m! times the actual measured Fischer inner. -/
theorem equal_contraction(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous m)(L:lap F=0):
 lapMoment m (conjPoly F*G)=((2:ℂ)^m*(m.factorial:ℂ))*Gaussian.inner F G:=by
 induction m generalizing F G with
 | zero=>rw [const_hom F HF,const_hom G HG,lapMoment_const];norm_num
 | succ m ih=>
   rw [lapMoment_succ,lap_mul,conj_lap,L,map_zero,zero_mul,zero_add,map_add,lapMoment_two,map_sum,
    harmonic_high_zero m (m+1) F (lap G) (by omega) HF L,zero_add]
   have E(i:Axis):lapMoment m (pderiv i (conjPoly F)*pderiv i G)=
    ((2:ℂ)^m*(m.factorial:ℂ))*Gaussian.inner (pderiv i F) (pderiv i G):=by
     rw [conj_deriv]
     have D:lap (pderiv i F)=0:=by rw [lap_comm_deriv,L,map_zero]
     exact ih _ _ (by simpa using HF.pderiv (i:=i)) (by simpa using HG.pderiv (i:=i)) D
   simp_rw [E,←mul_sum]
   rw [derivative_inner F G (m+1) HF,Nat.factorial_succ,pow_succ]
   push_cast;ring
/-- Unequal degrees m and m+2: one extra Laplacian hits the source
polynomial, the remaining m derivatives are the harmonic pairing. -/
theorem raised_contraction(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+2))(L:lap F=0):
 lapMoment (m+1) (conjPoly F*G)=((m:ℂ)+1)*((2:ℂ)^m*(m.factorial:ℂ))*Gaussian.inner F (lap G):=by
 induction m generalizing F G with
 | zero=>
   have H:=const_hom F HF
   have D:lap (C (F.coeff 0))=0:=by simp [dlap,pderiv_C]
   conv_lhs=>rw [H,lapMoment_succ,lap_mul,conj_lap,D,map_zero,zero_mul,zero_add]
   have E:∀i:Axis,pderiv i (conjPoly (C (F.coeff 0)))=0:=by intro i;rw [conj_deriv,pderiv_C,map_zero]
   simp only [E,zero_mul,sum_const_zero,mul_zero,add_zero]
   rw [←H,equal_contraction 0 F (lap G) HF (lap_hom 0 G HG) L]
   norm_num
 | succ m ih=>
   rw [lapMoment_succ,lap_mul,conj_lap,L,map_zero,zero_mul,zero_add,map_add,lapMoment_two,map_sum]
   rw [equal_contraction (m+1) F (lap G) HF (lap_hom (m+1) G HG) L]
   have E(i:Axis):lapMoment (m+1) (pderiv i (conjPoly F)*pderiv i G)=
    ((m:ℂ)+1)*((2:ℂ)^m*(m.factorial:ℂ))*Gaussian.inner (pderiv i F) (pderiv i (lap G)):=by
     rw [conj_deriv,←lap_comm_deriv]
     have D:lap (pderiv i F)=0:=by rw [lap_comm_deriv,L,map_zero]
     exact ih _ _ (by simpa using HF.pderiv (i:=i)) (by simpa using HG.pderiv (i:=i)) D
   simp_rw [E,←mul_sum]
   rw [derivative_inner F (lap G) (m+1) HF,pow_succ,Nat.factorial_succ]
   push_cast;ring
lemma real6_conj(i:Axis)(s:S):conj (real6 s i)=real6 s i:=by fin_cases i <;>simp [real6]
lemma real_eval_conj(F:P)(s:S):eval (real6 s) (conjPoly F)=conj (eval (real6 s) F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [conjPoly]
 | add a b ha hb=>rw [map_add,map_add,map_add,ha,hb,map_add]
 | mul_X f i h=>rw [map_mul,map_mul,map_mul,h,show conjPoly (X i)=X i by simp [conjPoly],eval_X,map_mul,real6_conj]
def harmonicScale(m:ℕ):ℝ:=2*Real.pi^3/((2:ℝ)^m*((m+2).factorial:ℝ))
/-- Original round S⁵ measure, every homogeneous harmonic polynomial
and arbitrary homogeneous polynomial of the same degree. This is the
precise conversion required by arbitrary KK polarization projectors. -/
theorem measured_harmonic(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous m)(L:lap F=0):
 (∫s:S,conj (eval (real6 s) F)*eval (real6 s) G ∂angular)=
 (harmonicScale m:ℂ)*Gaussian.inner F G:=by
 have H:(conjPoly F*G).IsHomogeneous (2*m):=by convert (conj_hom F m HF).mul HG using 1 <;>omega
 have A:=real_moment m (conjPoly F*G) H
 rw [sphereI_read,equal_contraction m F G HF HG L] at A
 simp only [map_mul,real_eval_conj] at A
 rw [A]
 unfold factor harmonicScale
 push_cast
 have K:(m.factorial:ℂ)≠0:=by positivity
 have J:((m+2).factorial:ℂ)≠0:=by positivity
 have H2:(2:ℂ)^m≠0:=pow_ne_zero _ (by norm_num)
 rw [show (4:ℂ)^m=((2:ℂ)^m)^2 by rw [←pow_mul,pow_mul'];norm_num]
 field_simp [K,J,H2] <;>ring
end AdS5CFT4.Protected.RoundFive.GeneralMoment
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.harmonic_high_zero
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.raised_contraction
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.measured_harmonic

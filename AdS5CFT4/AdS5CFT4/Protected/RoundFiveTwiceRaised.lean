import AdS5CFT4.Protected.RoundFiveRaisedPair
/-! One further real Laplacian in the spherical source integral.
For harmonic degree m against degree m+4, precisely two self-pairs
are left in the source. This follows by the original Cartesian
Laplacian recursion and measured Gaussian Euler adjoint; no
additional Wick combinatorial assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.GeneralMoment
open KK.Polarization RoundFive MvPolynomial Finset
open scoped ComplexConjugate
open MeasureTheory Real MixedExchange AdS5CFT4.Perturbative.BargmannTransport
theorem twice_contraction(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+4))(L:lap F=0):
 lapMoment (m+2) (conjPoly F*G)=((m:ℂ)+1)*((m:ℂ)+2)/2*((2:ℂ)^m*(m.factorial:ℂ))*Gaussian.inner F (lap (lap G)):=by
 induction m generalizing F G with
 | zero=>
   rw [lapMoment_succ,lap_mul,conj_lap,L,map_zero,zero_mul,zero_add,map_add,lapMoment_two,map_sum]
   have D:∀i:Axis,pderiv i (conjPoly F)=0:=by
      intro i;rw [const_hom F HF,conj_deriv,pderiv_C,map_zero]
   simp only [D,zero_mul,sum_const_zero,mul_zero,add_zero]
   rw [raised_contraction 0 F (lap G) HF (lap_hom 2 G HG) L]
   norm_num
 | succ m ih=>
   rw [lapMoment_succ,lap_mul,conj_lap,L,map_zero,zero_mul,zero_add,map_add,lapMoment_two,map_sum]
   have LG:(lap G).IsHomogeneous (m+1+2):=lap_hom (m+1+2) G (by convert HG using 1 <;>omega)
   rw [raised_contraction (m+1) F (lap G) HF LG L]
   have E(i:Axis):lapMoment (m+2) (pderiv i (conjPoly F)*pderiv i G)=
    ((m:ℂ)+1)*((m:ℂ)+2)/2*((2:ℂ)^m*(m.factorial:ℂ))*Gaussian.inner (pderiv i F) (pderiv i (lap (lap G))):=by
     rw [conj_deriv,←lap_comm_deriv,←lap_comm_deriv]
     have D:lap (pderiv i F)=0:=by rw [lap_comm_deriv,L,map_zero]
     exact ih _ _ (by simpa using HF.pderiv (i:=i)) (by convert HG.pderiv (i:=i) using 1 <;>omega) D
   simp_rw [E,←mul_sum]
   rw [derivative_inner F (lap (lap G)) (m+1) HF,pow_succ,Nat.factorial_succ]
   push_cast;ring
lemma twice_factor(m:ℕ):factor (m+2)*(((m:ℂ)+1)*((m:ℂ)+2)/2*((2:ℂ)^m*(m.factorial:ℂ)))=(harmonicScale (m+2):ℂ)/8:=by
 unfold factor harmonicScale;push_cast
 rw [Nat.factorial_succ (m+1),Nat.factorial_succ m,pow_succ (2:ℂ) (m+1),pow_succ (2:ℂ) m,pow_succ (4:ℂ) (m+1),pow_succ (4:ℂ) m]
 rw [show (4:ℂ)^m=((2:ℂ)^m)^2 by rw [←pow_mul,pow_mul'];norm_num]
 have A:(m.factorial:ℂ)≠0:=by positivity
 have B:((m+2+2).factorial:ℂ)≠0:=by positivity
 have H:(2:ℂ)^m≠0:=pow_ne_zero _ (by norm_num)
 have D:((m:ℂ)+1)≠0:=by exact_mod_cast (show m+1≠0 by omega)
 have E:((m:ℂ)+1+1)≠0:=by exact_mod_cast (show m+1+1≠0 by omega)
 push_cast
 field_simp [A,B,H,D,E] <;>ring
theorem measured_twice(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+4))(L:lap F=0):
 (∫s:S,conj (eval (real6 s) F)*eval (real6 s) G ∂angular)=
 (harmonicScale (m+2):ℂ)/8*Gaussian.inner F (lap (lap G)):=by
 have H:(conjPoly F*G).IsHomogeneous (2*(m+2)):=by convert (conj_hom F m HF).mul HG using 1 <;>omega
 have A:=real_moment (m+2) (conjPoly F*G) H
 rw [sphereI_read,twice_contraction m F G HF HG L] at A
 simp only [map_mul,real_eval_conj] at A
 rw [A]
 linear_combination Gaussian.inner F (lap (lap G))*twice_factor m
theorem twice_mirror(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+4))(L:lap F=0):
 (∫s:S,conj (eval (real6 s) G)*eval (real6 s) F ∂angular)=
 (harmonicScale (m+2):ℂ)/8*Gaussian.inner (lap (lap G)) F:=by
 have E:=congrArg conj (measured_twice m F G HF HG L)
 rw [←integral_conj,map_mul,inner_conj] at E
 have A:conj ((harmonicScale (m+2):ℂ)/8)=(harmonicScale (m+2):ℂ)/8:=by
   rw [←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.conj_ofReal]
 simp only [map_mul,Complex.conj_conj,A] at E
 simpa only [mul_comm] using E
end AdS5CFT4.Protected.RoundFive.GeneralMoment
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.twice_contraction
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.twice_mirror

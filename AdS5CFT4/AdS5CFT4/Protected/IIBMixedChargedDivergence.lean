import AdS5CFT4.Protected.IIBMixedChargedKilling
/-! Divergence of three genuine pieces of the charged angular curl.
The null polarization and rotation-plane orthogonality eliminate
the mixed terms; the residual coefficient is derived, not assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
open Finset Complex
open scoped BigOperators
lemma polCross_smooth(i j:Idx)(y:Chart):DifferentiableAt ℝ (polCross i j) y:=
 ((rot_smooth j y).const_mul _).sub ((rot_smooth i y).const_mul _)
lemma coordCross_smooth(i j:Idx)(y:Chart):DifferentiableAt ℝ (coordCross i j) y:=
 ((smooth_zc i y).mul (rot_smooth j y)).sub ((smooth_zc j y).mul (rot_smooth i y))
lemma pd_polCross(i j:Idx)(y:Chart):partDeriv (polCross i j) y i=pol i*rotK j i:=by
 unfold polCross
 rw [pd_sub _ _ _ _ ((rot_smooth j y).const_mul _) ((rot_smooth i y).const_mul _),
   pd_const _ _ _ _ (rot_smooth j y),pd_const _ _ _ _ (rot_smooth i y),pd_rot,pd_rot,rot_diag,mul_zero,sub_zero]
lemma pd_coordCross(i j:Idx)(y:Chart):partDeriv (coordCross i j) y i=
 rot j y+zc i y*rotK j i-(if j=i then 1 else 0)*rot i y:=by
 unfold coordCross
 rw [pd_sub (fun z=>zc i z*rot j z) (fun z=>zc j z*rot i z) y i ((smooth_zc i y).mul (rot_smooth j y)) ((smooth_zc j y).mul (rot_smooth i y)),
   pd_mul _ _ _ _ (smooth_zc i y) (rot_smooth j y),pd_mul _ _ _ _ (smooth_zc j y) (rot_smooth i y),
   pd_rot,pd_rot,pd_zc,pd_zc,rot_diag,if_pos rfl]
 ring
lemma p_dot_pCross(j:Idx)(y:Chart):(∑i:Idx,pol i*polCross i j y)=0:=by
 fin_cases j <;>norm_num [Fin.sum_univ_five,polCross,pol,rot,rotK,Complex.I_sq] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma x_dot_pCross(j:Idx)(y:Chart):(∑i:Idx,zc i y*polCross i j y)=numerator y*rot j y:=by
 fin_cases j <;>norm_num [Fin.sum_univ_five,polCross,pol,rot,rotK,numerator] <;>ring
lemma p_dot_xCross(j:Idx)(y:Chart):(∑i:Idx,pol i*coordCross i j y)=numerator y*rot j y:=by
 fin_cases j <;>norm_num [Fin.sum_univ_five,coordCross,pol,rot,rotK,numerator] <;>ring
lemma x_dot_xCross(j:Idx)(y:Chart):(∑i:Idx,zc i y*coordCross i j y)=(denominator y-1)*rot j y:=by
 unfold denominator
 fin_cases j <;>norm_num [Fin.sum_univ_five,coordCross,rot,rotK] <;>ring
lemma pCross_trace(j:Idx)(y:Chart):(∑i:Idx,partDeriv (polCross i j) y i)=0:=by simp_rw [pd_polCross];exact rot_pol j
lemma xCross_trace(j:Idx)(y:Chart):(∑i:Idx,partDeriv (coordCross i j) y i)=5*rot j y:=by
 simp_rw [pd_coordCross]
 fin_cases j <;>norm_num [Fin.sum_univ_five,rot,rotK] <;>ring
def rowK(r s:ℕ)(i j:Idx)(y:Chart):ℂ:=term r s y*rotK j i
def rowP(r s:ℕ)(i j:Idx)(y:Chart):ℂ:=term r s y*polCross i j y
def rowX(r s:ℕ)(i j:Idx)(y:Chart):ℂ:=term r s y*coordCross i j y
lemma rowK_smooth(r s:ℕ)(i j:Idx)(y:Chart):DifferentiableAt ℝ (rowK r s i j) y:=(smooth_term r s y).mul_const _
lemma rowP_smooth(r s:ℕ)(i j:Idx)(y:Chart):DifferentiableAt ℝ (rowP r s i j) y:=(smooth_term r s y).mul (polCross_smooth i j y)
lemma rowX_smooth(r s:ℕ)(i j:Idx)(y:Chart):DifferentiableAt ℝ (rowX r s i j) y:=(smooth_term r s y).mul (coordCross_smooth i j y)
lemma divK(r s:ℕ)(j:Idx)(y:Chart):
 (∑i:Idx,partDeriv (rowK r s i j) y i)= -2*(s:ℂ)*term r (s+1) y*rot j y:=by
 have E(i:Idx):partDeriv (rowK r s i j) y i=
   ((r:ℂ)*term (r-1) s y)*(pol i*rotK j i)-(2*(s:ℂ)*term r (s+1) y)*(zc i y*rotK j i):=by
   unfold rowK
   rw [pd_mul (term r s) (fun _=>rotK j i) y i (smooth_term _ _ y) (differentiableAt_const _),actual_term_derivative]
   have Z:partDeriv (fun _=>rotK j i) y i=0:=by simp [partDeriv]
   rw [Z];ring
 simp_rw [E,sum_sub_distrib,←mul_sum,rot_pol,rot_coord];ring
lemma divP(r s:ℕ)(j:Idx)(y:Chart):
 (∑i:Idx,partDeriv (rowP r s i j) y i)= -2*(s:ℂ)*term (r+1) (s+1) y*rot j y:=by
 have E(i:Idx):partDeriv (rowP r s i j) y i=
   term r s y*partDeriv (polCross i j) y i+
   ((r:ℂ)*term (r-1) s y)*(pol i*polCross i j y)-(2*(s:ℂ)*term r (s+1) y)*(zc i y*polCross i j y):=by
   unfold rowP;rw [pd_mul _ _ _ _ (smooth_term _ _ y) (polCross_smooth i j y),actual_term_derivative];ring
 simp_rw [E,sum_sub_distrib,sum_add_distrib,←mul_sum,pCross_trace,p_dot_pCross,x_dot_pCross]
 have H:=term_num r (s+1) y
 linear_combination -2*(s:ℂ)*rot j y*H
lemma divX(r s:ℕ)(j:Idx)(y:Chart):
 (∑i:Idx,partDeriv (rowX (r+1) s i j) y i)=
 ((r:ℂ)+6)*term (r+1) s y*rot j y-2*(s:ℂ)*(denominator y-1)*term (r+1) (s+1) y*rot j y:=by
 have E(i:Idx):partDeriv (rowX (r+1) s i j) y i=
   term (r+1) s y*partDeriv (coordCross i j) y i+
   (((r:ℂ)+1)*term r s y)*(pol i*coordCross i j y)-(2*(s:ℂ)*term (r+1) (s+1) y)*(zc i y*coordCross i j y):=by
   unfold rowX;rw [pd_mul _ _ _ _ (smooth_term _ _ y) (coordCross_smooth i j y),actual_term_derivative]
   simp only [Nat.cast_succ,Nat.add_one_sub_one]
   ring
 simp_rw [E,sum_sub_distrib,sum_add_distrib,←mul_sum,xCross_trace,p_dot_xCross,x_dot_xCross]
 have H:=term_num r s y
 linear_combination ((r:ℂ)+1)*rot j y*H
def weightedCurl(L:ℝ)(n:ℕ)(i j:Idx)(y:Chart):ℂ:=
 16*(L:ℂ)*rowK (n+1) (n+4) i j y+
 8*(L:ℂ)*((n:ℂ)+1)*rowP n (n+4) i j y-
 16*(L:ℂ)*((n:ℂ)+3)*rowX (n+1) (n+5) i j y
lemma weighted_curl_original(L:ℝ)(n:ℕ)(i j:Idx)(y:Chart):(sScale L y:ℂ)*curl n i j y=weightedCurl L n i j y:=by
 rw [scale_den]
 unfold weightedCurl rowK rowP rowX curl term invPower
 rw [show n+4=(n+3)+1 by omega,show n+5=((n+3)+1)+1 by omega,pow_succ _ (n+3),pow_succ _ (n+3+1)]
 ring
lemma weightedCurl_smooth(L:ℝ)(n:ℕ)(i j:Idx)(y:Chart):DifferentiableAt ℝ (weightedCurl L n i j) y:=
 (((rowK_smooth _ _ i j y).const_mul _).add ((rowP_smooth _ _ i j y).const_mul _)).sub ((rowX_smooth _ _ i j y).const_mul _)
lemma weightedCurl_pd(L:ℝ)(n:ℕ)(i j:Idx)(y:Chart):
 partDeriv (weightedCurl L n i j) y i=
 16*(L:ℂ)*partDeriv (rowK (n+1) (n+4) i j) y i+
 8*(L:ℂ)*((n:ℂ)+1)*partDeriv (rowP n (n+4) i j) y i-
 16*(L:ℂ)*((n:ℂ)+3)*partDeriv (rowX (n+1) (n+5) i j) y i:=by
 unfold weightedCurl
 rw [pd_sub (fun z=>16*(L:ℂ)*rowK (n+1) (n+4) i j z+8*(L:ℂ)*((n:ℂ)+1)*rowP n (n+4) i j z)
   (fun z=>16*(L:ℂ)*((n:ℂ)+3)*rowX (n+1) (n+5) i j z) y i
   (((rowK_smooth _ _ i j y).const_mul _).add ((rowP_smooth _ _ i j y).const_mul _)) ((rowX_smooth _ _ i j y).const_mul _),
   pd_add (fun z=>16*(L:ℂ)*rowK (n+1) (n+4) i j z)
   (fun z=>8*(L:ℂ)*((n:ℂ)+1)*rowP n (n+4) i j z) y i ((rowK_smooth _ _ i j y).const_mul _) ((rowP_smooth _ _ i j y).const_mul _),
   pd_const _ _ _ _ (rowK_smooth _ _ i j y),pd_const _ _ _ _ (rowP_smooth _ _ i j y),pd_const _ _ _ _ (rowX_smooth _ _ i j y)]
/-- Exact selected charged curved curl divergence. -/
theorem charged_curl_divergence(L:ℝ)(n:ℕ)(j:Idx)(y:Chart):
 (∑i:Idx,partDeriv (weightedCurl L n i j) y i)=
 -32*(L:ℂ)*((n:ℂ)+3)*((n:ℂ)+5)*term (n+1) (n+6) y*rot j y:=by
 simp_rw [weightedCurl_pd,sum_sub_distrib,sum_add_distrib,←mul_sum,divK,divP,divX]
 simp only [Nat.cast_add,Nat.cast_ofNat]
 rw [show n+4+1=n+5 by omega,show n+5+1=n+6 by omega]
 have H:=term_den (n+1) (n+5) y
 linear_combination 32*(L:ℂ)*((n:ℂ)+3)*((n:ℂ)+5)*rot j y*H
def weightedOmega(L:ℝ)(n:ℕ)(i:Idx)(y:Chart):ℂ:=32*(L:ℂ)^3*term (n+1) (n+6) y*rot i y
lemma weighted_omega_original(L:ℝ)(n:ℕ)(i:Idx)(y:Chart):
 ((sScale L y)^3:ℝ)*cov n i y=weightedOmega L n i y:=by
 push_cast;rw [scale_den];unfold weightedOmega cov term invPower
 rw [show n+6=(n+3)+3 by omega,pow_add _ (n+3) 3];ring
lemma weightedOmega_smooth(L:ℝ)(n:ℕ)(i:Idx)(y:Chart):DifferentiableAt ℝ (weightedOmega L n i) y:=
 ((smooth_term _ _ y).const_mul _).mul (rot_smooth i y)
theorem charged_omega_divergence(L:ℝ)(n:ℕ)(y:Chart):
 (∑i:Idx,partDeriv (weightedOmega L n i) y i)=0:=by
 have E(i:Idx):partDeriv (weightedOmega L n i) y i=
   (32*(L:ℂ)^3*((n:ℂ)+1)*term n (n+6) y)*(pol i*rot i y)-
   (64*(L:ℂ)^3*((n:ℂ)+6)*term (n+1) (n+7) y)*(zc i y*rot i y):=by
   unfold weightedOmega
   rw [pd_mul _ _ _ _ ((smooth_term _ _ y).const_mul _) (rot_smooth i y),pd_rot,rot_diag,pd_const _ _ _ _ (smooth_term _ _ y),actual_term_derivative]
   simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat,Nat.add_one_sub_one]
   rw [show n+6+1=n+7 by omega]
   ring
 simp_rw [E,sum_sub_distrib,←mul_sum,rot_orthogonal,rot_tangent];ring
theorem charged_mass_density{L:ℝ}(hL:0<L)(n:ℕ)(j:Idx)(y:Chart):
 (∑i:Idx,partDeriv (weightedCurl L n i j) y i)=
 -(((n:ℂ)+3)*((n:ℂ)+5)/(L:ℂ)^2)*weightedOmega L n j y:=by
 rw [charged_curl_divergence];unfold weightedOmega
 have H:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [H] <;>ring
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.charged_mass_density
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.charged_omega_divergence

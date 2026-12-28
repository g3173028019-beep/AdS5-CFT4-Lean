import AdS5CFT4.Protected.IIBMixedKillingJets
/-! Direct curved-coordinate divergence for the mixed G3 vector's
actual S5 Killing covector. The co-closedness and eigenvalue 8/L²
are computed through literal Frechet partial derivatives before
any use of the external Proca equation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex
open scoped BigOperators
def crossed(i j:Idx)(y:Chart):ℂ:=zc i y*rotation j y-zc j y*rotation i y
lemma smooth_cross(i j:Idx)(y:Chart):DifferentiableAt ℝ (crossed i j) y:=
 ((smooth_zc i y).mul (rotation_smooth j y)).sub ((smooth_zc j y).mul (rotation_smooth i y))
lemma pd_cross(i j:Idx)(y:Chart):
 partDeriv (crossed i j) y i=rotation j y+zc i y*skew j i-(if j=i then 1 else 0)*rotation i y:=by
 unfold crossed
 rw [pd_sub (fun z=>zc i z*rotation j z) (fun z=>zc j z*rotation i z) y i ((smooth_zc i y).mul (rotation_smooth j y)) ((smooth_zc j y).mul (rotation_smooth i y)),
 pd_mul _ _ _ _ (smooth_zc i y) (rotation_smooth j y),pd_mul _ _ _ _ (smooth_zc j y) (rotation_smooth i y),
 pd_rotation,pd_rotation,pd_zc,pd_zc,skew_diag,if_pos rfl]
 ring
def weightedCurl(L:ℝ)(i j:Idx)(y:Chart):ℂ:=16*(L:ℂ)*invPower 3 y*skew j i-32*(L:ℂ)*invPower 4 y*crossed i j y
lemma weightedCurl_original(L:ℝ)(i j:Idx)(y:Chart):
 (sScale L y:ℂ)*curlCoeff i j y=weightedCurl L i j y:=by
 rw [scale_den]
 unfold curlCoeff weightedCurl crossed invPower
 ring
lemma weightedCurl_smooth(L:ℝ)(i j:Idx)(y:Chart):DifferentiableAt ℝ (weightedCurl L i j) y:=by
 unfold weightedCurl
 exact (((smooth_inv 3 y).const_mul _).mul_const _).sub (((smooth_inv 4 y).const_mul _).mul (smooth_cross i j y))
lemma pd_weightedCurl(L:ℝ)(i j:Idx)(y:Chart):
 partDeriv (weightedCurl L i j) y i=
 -96*(L:ℂ)*zc i y*invPower 4 y*skew j i+
 256*(L:ℂ)*zc i y*invPower 5 y*crossed i j y-
 32*(L:ℂ)*invPower 4 y*(rotation j y+zc i y*skew j i-(if j=i then 1 else 0)*rotation i y):=by
 have H:=((smooth_inv 3 y).const_mul (16*(L:ℂ))).mul_const (skew j i)
 have K:=((smooth_inv 4 y).const_mul (32*(L:ℂ))).mul (smooth_cross i j y)
 unfold weightedCurl
 rw [pd_sub (fun z=>16*(L:ℂ)*invPower 3 z*skew j i) (fun z=>32*(L:ℂ)*invPower 4 z*crossed i j z) y i H K,pd_mul _ _ _ _ ((smooth_inv 3 y).const_mul _) (differentiableAt_const _),
 pd_mul _ _ _ _ ((smooth_inv 4 y).const_mul _) (smooth_cross i j y),
 pd_const _ _ _ _ (smooth_inv 3 y),pd_const _ _ _ _ (smooth_inv 4 y),pd_invPower,pd_invPower,pd_cross]
 have E:partDeriv (fun _=>skew j i) y i=0:=by simp [partDeriv]
 rw [E];norm_num;ring
lemma inv_reduce(n:ℕ)(y:Chart):denominator y*invPower (n+1) y=invPower n y:=by
 unfold invPower;rw [pow_succ];field_simp [den_ne y]
theorem curl_divergence(L:ℝ)(j:Idx)(y:Chart):
 (∑i:Idx,partDeriv (weightedCurl L i j) y i)= -256*(L:ℂ)*invPower 5 y*rotation j y:=by
 simp_rw [pd_weightedCurl]
 have E:denominator y*invPower 5 y=invPower 4 y:=inv_reduce 4 y
 have D:denominator y=1+∑i:Idx,zc i y^2:=rfl
 have T:invPower 4 y= (1+∑i:Idx,zc i y^2)*invPower 5 y:=by rw [←D,E]
 rw [T]
 fin_cases j <;>norm_num [Fin.sum_univ_five,crossed,rotation,skew] <;>ring
def weightedOmega(L:ℝ)(i:Idx)(y:Chart):ℂ:=32*(L:ℂ)^3*invPower 5 y*rotation i y
lemma weightedOmega_original(L:ℝ)(i:Idx)(y:Chart):
 ((sScale L y)^3:ℝ)*killed i y=weightedOmega L i y:=by
 push_cast;rw [scale_den]
 unfold weightedOmega killed invPower;ring
lemma weightedOmega_smooth(L:ℝ)(i:Idx)(y:Chart):DifferentiableAt ℝ (weightedOmega L i) y:=
 ((smooth_inv 5 y).const_mul _).mul (rotation_smooth i y)
lemma pd_weightedOmega(L:ℝ)(i:Idx)(y:Chart):
 partDeriv (weightedOmega L i) y i= -320*(L:ℂ)^3*zc i y*invPower 6 y*rotation i y:=by
 unfold weightedOmega
 rw [pd_mul _ _ _ _ ((smooth_inv 5 y).const_mul _) (rotation_smooth i y),pd_rotation,skew_diag,pd_const _ _ _ _ (smooth_inv 5 y),pd_invPower]
 norm_num;ring
theorem omega_divergence(L:ℝ)(y:Chart):(∑i:Idx,partDeriv (weightedOmega L i) y i)=0:=by
 simp_rw [pd_weightedOmega]
 have E:(∑i:Idx,(-320*(L:ℂ)^3)*zc i y*invPower 6 y*rotation i y)=
   (-320*(L:ℂ)^3*invPower 6 y)*(∑i:Idx,zc i y*rotation i y):=by rw [mul_sum];apply sum_congr rfl;intro i hi;ring
 rw [E,rotation_tangent,mul_zero]
theorem original_curl_divergence{L:ℝ}(hL:0<L)(j:Idx)(y:Chart):
 (∑i:Idx,partDeriv (fun z=>(sScale L z:ℂ)*curlCoeff i j z) y i)=
  -(8/(L:ℂ)^2)*weightedOmega L j y:=by
 simp_rw [weightedCurl_original]
 rw [curl_divergence]
 unfold weightedOmega
 have H:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [H];ring
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.original_curl_divergence
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.omega_divergence

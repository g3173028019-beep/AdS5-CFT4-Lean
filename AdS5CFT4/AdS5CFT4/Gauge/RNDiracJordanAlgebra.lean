import AdS5CFT4.Gauge.RNDiracDGR
/-! At vanishing discriminant the physical massive DGR block is
nonzero nilpotent (its diagonal mass is nonzero). Construct a
genuine Jordan chain, not two fictitious independent eigenvectors.
The derivative of the generalized logarithmic mode will supply
the missing radial term. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Complex Matrix
def jordanSeed:V2:=![1,0]
def jordanVec(M Q K:ℝ):V2:=indicial M Q K*ᵥjordanSeed
theorem jordan_nonzero {M:ℝ}(N:M≠0)(Q K:ℝ):jordanVec M Q K≠0:=by
  intro H
  have E:=congrFun H 0
  have T:(jordanVec M Q K) 0=(M:ℂ):=by norm_num [jordanVec,jordanSeed,indicial,mulVec,dotProduct,Fin.sum_univ_two]
  rw [T] at E
  exact N (Complex.ofReal_eq_zero.mp E)
theorem jordan_chain {M Q K:ℝ}(D:discriminant M Q K=0):
    indicial M Q K*ᵥjordanVec M Q K=0:=by
  unfold jordanVec
  rw [Matrix.mulVec_mulVec,indicial_square,D,Complex.ofReal_zero,zero_smul,Matrix.zero_mulVec]
theorem jordan_profile_nonzero {M Q K:ℝ}(N:M≠0)(D:discriminant M Q K=0)(c:ℂ):
    jordanSeed+c • jordanVec M Q K≠0:=by
  intro H
  have E:=congrArg (fun u:V2=>indicial M Q K*ᵥu) H
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,jordan_chain D,smul_zero,add_zero,Matrix.mulVec_zero] at E
  exact jordan_nonzero N Q K E
theorem actual_generalized_matrix {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(e m q p k:ℝ)(s:Fin 2)
    (w u:V2)(J:indicial (physicalM ell m) (q*e) (physicalK ell b e p k s)*ᵥw=u):
    fullModeMat ell b z e m q p (1/2) 0 k*ᵥembed s w=
      (-1/(ell:ℂ)) • (gamma 0*ᵥembed s u):=by
  rw [true_helicity_action ep bp zp,radial_embed,←embed_smul]
  have T:=congrArg (fun M:M2=>M*ᵥw) (normalize_reduced (z:=z) ep bp e m q p (1/2) 0 k s)
  simp only [Matrix.smul_mulVec,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,physicalQ,zero_mul,add_zero,sub_self,zero_smul,zero_sub,Matrix.neg_mulVec] at T
  rw [J] at T
  have S:=congrArg (fun y:V2=>radial2*ᵥy) T
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,radial2_square,Matrix.one_mulVec,Matrix.mulVec_neg] at S
  have L:(ell:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ep.ne'
  have E:=congrArg (fun y:V2=>(1/(ell:ℂ)) • y) S
  rw [smul_smul,div_mul_cancel₀ _ L,one_smul,smul_neg,←neg_smul] at E
  simpa [neg_div] using congrArg (embed s) E
#print axioms jordan_chain
#print axioms jordan_profile_nonzero
#print axioms actual_generalized_matrix
end AdS5CFT4.Gauge.RNDirac

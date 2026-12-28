import AdS5CFT4.SUSY.PestunS4Twistor

/-! Physical complex Weyl initial-data assignment for the explicit
round-sphere CKS pair. In our 32-component convention ε uses the
positive ten-dimensional Weyl half and tilde the negative one.
The free s and c parameters are recognized via true north
initial values. No Euclidean MW reality or global off-shell
localization superalgebra is postulated. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunS4
open IIBSpin EuInstanton

lemma gam_chiral(i:Fin 4):chirality*gam i= -(gam i*chirality):=by
 unfold gam EΓ
 rw [mul_smul_comm,smul_mul_assoc,chirality_anti10,smul_neg]
lemma slash_chiral(x:X4):chirality*xslash x= -(xslash x*chirality):=by
 unfold xslash
 simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,gam_chiral,smul_neg,Finset.sum_neg_distrib]
lemma slash_flip(x:X4)(v:V32)(e:ℂ)(h:chirality *ᵥ v=e • v):
 chirality *ᵥ (xslash x *ᵥ v)=(-e) • (xslash x *ᵥ v):=by
 rw [Matrix.mulVec_mulVec,slash_chiral,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,h,
  Matrix.mulVec_smul,neg_smul]

theorem wave_positive(r:ℝ)(x:X4)(s c:V32)
 (hs:chirality *ᵥ s=s)(hc:chirality *ᵥ c= -c):chirality *ᵥ wave r x s c=wave r x s c:=by
 have H:=slash_flip x c (-1:ℂ) (by simpa using hc)
 unfold wave rawWave
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.mulVec_smul,Matrix.mulVec_add,hs,H]
 simp

theorem tilde_negative(r:ℝ)(x:X4)(s c:V32)
 (hs:chirality *ᵥ s=s)(hc:chirality *ᵥ c= -c):chirality *ᵥ tilde r x s c= -tilde r x s c:=by
 have H:=slash_flip x s (1:ℂ) (by simpa using hs)
 unfold tilde
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.mulVec_smul,Matrix.mulVec_sub,hs,hc,H,neg_one_smul,smul_neg,neg_smul]
 module

theorem initial_pair(r:ℝ)(s c:V32):wave r 0 s c=s∧tilde r 0 s c=c:=by
 have H:omega r 0=1:=by simp [omega,den,sqNorm]
 have G:xslash 0=0:=by simp [xslash]
 simp [wave,tilde,rootOmega,H,rawWave,G]

theorem explicit_data_injective(r:ℝ)(s c u v:V32)
 (E:wave r 0 s c=wave r 0 u v)(T:tilde r 0 s c=tilde r 0 u v):s=u∧c=v:=by
 rw [(initial_pair r s c).1,(initial_pair r u v).1] at E
 rw [(initial_pair r s c).2,(initial_pair r u v).2] at T
 exact ⟨E,T⟩
#print axioms wave_positive
#print axioms tilde_negative
#print axioms initial_pair
end AdS5CFT4.SUSY.PestunS4

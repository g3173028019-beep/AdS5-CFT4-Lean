import AdS5CFT4.SUSY.PWMMFermionSpectrum
/-! The selected signed spectral maps preserve the actual positive
Weyl constraint of the original ten-dimensional gaugino.
The original spatial Dirac equation's sign is read before
imposing the real Majorana frequency pairing. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.PWMM
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
def chirOp(k:ℕ):Op k:=spinOp k chirality
lemma σ_chiral(i:Fin 3):chirality*σ i=σ i*chirality:=by
 unfold σ
 rw [mul_smul_comm,smul_mul_assoc]
 exact congrArg (fun M:M32=>Complex.I • M) (Cylinder.J_even i)
lemma chir_S(k:ℕ)(i:Fin 3):chirOp k*S k i=S k i*chirOp k:=by
 unfold chirOp S
 rw [←spinOp_mul,←spinOp_mul,σ_chiral]
lemma chir_O(k:ℕ)(i:Fin 3):chirOp k*O k i=O k i*chirOp k:=by
 apply LinearMap.ext;intro P;funext s
 change (∑t:S32,chirality s t • AdS5CFT4.SUSY.PWMM.L k i (P t))=
    AdS5CFT4.SUSY.PWMM.L k i (∑t:S32,chirality s t • P t)
 simp [map_sum,map_smul]
lemma chir_term(k:ℕ)(i:Fin 3):chirOp k*(S k i*O k i)=(S k i*O k i)*chirOp k:=by
 rw [←mul_assoc,chir_S,mul_assoc,chir_O,←mul_assoc]
lemma chir_T(k:ℕ):chirOp k*Tspin k=Tspin k*chirOp k:=by
 unfold Tspin
 simp only [mul_add,add_mul,chir_term]
set_option maxRecDepth 2048 in
lemma chir_T_apply(k:ℕ)(P:Ψ k):chirOp k (Tspin k P)=Tspin k (chirOp k P):=by
 change (chirOp k*Tspin k) P=(Tspin k*chirOp k) P
 rw [chir_T]
theorem actual_chiral_projection(k l:ℕ)(P:Ψ k)(h:chirOp k P=P):
 chirOp k (high k l P)=high k l P∧chirOp k (low k l P)=low k l P:=by
 constructor
 · unfold high;rw [map_smul,map_add,map_smul,chir_T_apply,h]
 · unfold low;rw [map_smul,map_sub,map_smul,chir_T_apply,h]
/-- Multiplication by the genuine spatial Clifford volume converts
the signed mass eigenvector back to the original Dirac spatial row. -/
theorem actual_spatial_eigen(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(k:ℕ)(P:Ψ k)(m:ℂ)
 (hm:signedMass R k P=m • P):
 originalSpatial R q k P=m • spinOp k Cylinder.vol P:=by
 have V:Cylinder.vol*(-Cylinder.vol)=1:=by rw [mul_neg,Cylinder.vol_sq,neg_neg]
 have H:=congrArg (fun A:Op k=>spinOp k Cylinder.vol*A) (actual_original_mass R hr hq k)
 rw [←mul_assoc,←spinOp_mul,V,spinOp_one,one_mul] at H
 rw [H]
 change spinOp k Cylinder.vol (signedMass R k P)=_
 rw [hm,map_smul]
#print axioms actual_chiral_projection
#print axioms actual_spatial_eigen
end AdS5CFT4.SUSY.IIBSpin.PWMM

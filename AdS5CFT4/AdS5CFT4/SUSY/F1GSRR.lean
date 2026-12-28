import AdS5CFT4.SUSY.SchurF1KappaVolume
/-! Actual straight F1 quadratic Green–Schwarz RR matrix, in
the θ¹=θ² gauge (physical input arXiv:1309.1581v3 §4, Eq.4.1,
4.8, 4.13). Lowered timelike Γ0 flips the oriented AdS
five-gamma volume relative to va. At radius L the RR coefficient
has the physical inverse-length 1/L. This is a selected
quadratic operator, not an all-loop quantization or gauge proof.
-/ 
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.F1GS

def Gstar:M32:=(-Complex.I) • va
lemma lower_time:gLower 0= -(ga 0):=by simp [gLower,η]
lemma lower_spatial(i:Fin 5)(h:i≠0):gLower i=ga i:=by simp [gLower,η,h]
lemma Gstar_volume:Gstar=Complex.I • (GALower 0*GALower 1*GALower 2*GALower 3*GALower 4):=by
 simp only [Gstar,va,GALower_odd,GA,lower_time,lower_spatial 1 (by decide),lower_spatial 2 (by decide),
  lower_spatial 3 (by decide),lower_spatial 4 (by decide),oddA,Matrix.fromBlocks_neg,aK_smul]
 have H:oddA (-(ga 0))= -(oddA (ga 0)):=by rw [←neg_one_smul ℂ _,oddA_smul,neg_one_smul]
 change (-Complex.I) • (GA 0*GA 1*GA 2*GA 3*GA 4)=
   Complex.I • (oddA (-(ga 0))*GA 1*GA 2*GA 3*GA 4)
 rw [H,show oddA (ga 0)=GA 0 from rfl,neg_mul,neg_mul,neg_mul,neg_mul,smul_neg,neg_smul]
lemma Gstar_exact:Gstar=oddA 1:=by
 rw [Gstar,aVolume,Matrix.fromBlocks_smul,oddA,aK_one]
 simp [smul_smul,Complex.I_mul_I,neg_smul]

lemma r0_anti:rGamma*gLower 0= -(gLower 0*rGamma):=by
 rw [lower_anticomm 0 (by decide),neg_neg]
lemma r0_diag:gLower 0*gLower 0= -(1:M):=by
 rw [lower_diag];simp [η]
lemma odd_neg(A:M):oddA (-A)= -(oddA A):=by rw [←neg_one_smul ℂ A,oddA_smul,neg_one_smul]

def gsNumerator(L z:ℝ):M32:=
 f1gamma L z 0*Gstar*f1gamma L z 1-f1gamma L z 1*Gstar*f1gamma L z 0
theorem gs_numerator(L z:ℝ):
 gsNumerator L z=(2*((L/z:ℝ):ℂ)^2) • oddA (gLower 0*rGamma):=by
 unfold gsNumerator
 simp only [f1gamma,if_true,show (1:Fin 2)≠0 by decide,if_false,GALower_odd,lower_radial,Gstar_exact,
  smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [aa,aa,mul_one,mul_one,ea,ea,r0_anti,odd_neg]
 module

def gsMass(L z:ℝ):M32:=
 (Complex.I/(2*(L:ℂ)*(Real.sqrt (-(f1metric L z).det):ℂ))) • gsNumerator L z
theorem gs_mass{L z:ℝ}(hL:0<L)(hz:0<z):
 gsMass L z=(Complex.I/(L:ℂ)) • oddA (gLower 0*rGamma):=by
 rw [gsMass,gs_numerator,f1_sqrt hL hz,smul_smul]
 have H:((L/z:ℝ):ℂ)≠0:=by exact_mod_cast div_ne_zero hL.ne' hz.ne'
 have E:(Complex.I/(2*(L:ℂ)*(((L/z)^2:ℝ):ℂ)))*(2*((L/z:ℝ):ℂ)^2)=Complex.I/(L:ℂ):=by
  rw [Complex.ofReal_pow]
  field_simp [H,show (L:ℂ)≠0 by exact_mod_cast hL.ne']
 rw [E]

theorem gs_mass_chiral{L z:ℝ}(hL:0<L)(hz:0<z)(v:V16):
 gsMass L z *ᵥ left v=right ((Complex.I/(L:ℂ)) • (f1J *ᵥ v)):=by
 rw [gs_mass hL hz,Matrix.smul_mulVec,oddA_left_vec]
 ext p;rcases p with p|p <;> simp [right,f1J]

#print axioms Gstar_volume
#print axioms gs_numerator
#print axioms gs_mass
#print axioms gs_mass_chiral
end AdS5CFT4.SUSY.IIBSpin.F1GS

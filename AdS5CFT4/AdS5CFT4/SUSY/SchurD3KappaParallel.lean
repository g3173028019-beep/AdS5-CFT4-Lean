import AdS5CFT4.SUSY.SchurKillingTenProductVectors
/-! Actual zero-worldvolume-F parallel D3 in Lorentzian Poincare AdS5.
Input: the standard classical D3 κ matrix, normalized oriented pulled-back
four-gamma volume, with the BPS orientation Γκ ε=iε as in
[hep-th/0608060] Appendix A.2–A.5. The determinant, Clifford,
orientation and reduction on the genuine IIB positive chirality are
derived in our own convention. No full D-brane fermionic action claim. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin

def d3metric(L z:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 Matrix.diagonal (fun i=>η i.castSucc*(L/z)^2)
def d3gamma(L z:ℝ)(i:Fin 4):M32:=((L/z:ℝ):ℂ) • GALower i.castSucc
def d3vol(L z:ℝ):M32:=d3gamma L z 0*d3gamma L z 1*d3gamma L z 2*d3gamma L z 3
def d3kappa(L z:ℝ):M32:=(-Complex.I/(√(-Matrix.det (d3metric L z)):ℝ)) • d3vol L z
theorem d3det(L z:ℝ):Matrix.det (d3metric L z)= -(L/z)^8:=by
 rw [d3metric,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ,η]
 ring
theorem d3sqrt{L z:ℝ}(hL:0<L)(hz:0<z):
 √(-Matrix.det (d3metric L z))=(L/z)^4:=by
 rw [d3det,neg_neg,show (L/z)^8=((L/z)^4)^2 by ring,Real.sqrt_sq (by positivity)]
lemma gLower_word:gLower 0*gLower 1*gLower 2*gLower 3=(-Complex.I) • rGamma:=by
 have V:(gLower 0*gLower 1*gLower 2*gLower 3)*rGamma=(-Complex.I) • (1:M):=by
  have A:gLower 0= -ga 0:=by norm_num [gLower,η]
  have B:gLower 1=ga 1:=by norm_num [gLower,η]
  have C:gLower 2=ga 2:=by norm_num [gLower,η]
  have D:gLower 3=ga 3:=by norm_num [gLower,η]
  rw [A,B,C,D,rGamma,show rid=4 from rfl,neg_mul,neg_mul,neg_mul,neg_mul,ga_volume,neg_smul]
 calc
  _=(gLower 0*gLower 1*gLower 2*gLower 3)*rGamma*rGamma :=by rw [show (gLower 0*gLower 1*gLower 2*gLower 3)*rGamma*rGamma=
    (gLower 0*gLower 1*gLower 2*gLower 3)*(rGamma*rGamma) by noncomm_ring,r_square,mul_one]
  _=_:=by rw [V,smul_mul_assoc,one_mul]
lemma evenA_smul_general(c:ℂ)(A:M):evenA (c • A)=c • evenA A:=by
 simp [evenA,aK_smul,Matrix.fromBlocks_smul]
lemma evenA_mul_general(A B:M):evenA A*evenA B=evenA (A*B):=by
 simp [evenA,Matrix.fromBlocks_multiply,aK_mul]
lemma d3_word(L z:ℝ):d3vol L z=((L/z:ℝ):ℂ)^4 • evenA (gLower 0*gLower 1*gLower 2*gLower 3):=by
 unfold d3vol d3gamma
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,GALower_odd,aa,ea]
 congr 1
 ring
theorem d3_physical_projector{L z:ℝ}(hL:0<L)(hz:0<z):
 d3kappa L z= -(evenA rGamma):=by
 rw [d3kappa,d3sqrt hL hz,d3_word,gLower_word,evenA_smul_general,smul_smul,smul_smul]
 have E:((L/z:ℝ):ℂ)≠0:=by exact_mod_cast (div_ne_zero hL.ne' hz.ne')
 have F:(-Complex.I/(((L/z)^4:ℝ):ℂ))*((L/z:ℝ):ℂ)^4*(-Complex.I)=(-1:ℂ):=by
  push_cast
  field_simp [E]
  rw [pow_two,Complex.I_mul_I]
 rw [F,neg_one_smul]
theorem d3_projector_square{L z:ℝ}(hL:0<L)(hz:0<z):d3kappa L z*d3kappa L z=1:=by
 rw [d3_physical_projector hL hz,neg_mul,mul_neg,neg_neg,evenA_mul_general,r_square]
 rw [evenA,aK_one,Matrix.fromBlocks_one]
lemma evenA_left(A:M)(u v:V4):evenA A *ᵥ left (tens u v)=left (tens u (A *ᵥ v)):=by
 have E:=aK_tensor A u v
 ext p;rcases p with i|i<;>
 simp [evenA,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
 exact congrFun E i
theorem d3_actual_action{L z:ℝ}(hL:0<L)(hz:0<z)(u v:V4):
 d3kappa L z *ᵥ left (tens u v)= -left (tens u (rGamma *ᵥ v)):=by
 rw [d3_physical_projector hL hz,Matrix.neg_mulVec,evenA_left]
#print axioms d3det
#print axioms d3sqrt
#print axioms d3_physical_projector
#print axioms d3_projector_square
#print axioms d3_actual_action
end AdS5CFT4.SUSY.IIBSpin

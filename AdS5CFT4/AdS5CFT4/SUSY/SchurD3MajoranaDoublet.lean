import AdS5CFT4.SUSY.SchurMajoranaChiralGamma
import AdS5CFT4.SUSY.SchurIIBMajoranaWeyl
/-! Translate the already checked actual parallel-D3 complex κ
projector into the genuine two real IIB Majorana-Weyl spinors.
The normalized four-gamma volume J is real for the actual
Majorana structure and J²=−1; κ=−iJ mixes the two real components.
This checks rather than postulates the conventional doublet form. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

def d3CliffVolume16:M16:=(-Complex.I) • aK rGamma
lemma d3Cliff_square:d3CliffVolume16*d3CliffVolume16= -(1:M16):=by
 unfold d3CliffVolume16
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,aK_mul,r_square,aK_one,
     show (-Complex.I)*(-Complex.I)=(-1:ℂ) by rw [neg_mul,mul_neg,neg_neg,Complex.I_mul_I],neg_one_smul]
theorem d3Cliff_real(v:V16):
 majorana16 (d3CliffVolume16 *ᵥ v)=d3CliffVolume16 *ᵥ majorana16 v:=by
 unfold d3CliffVolume16
 rw [Matrix.smul_mulVec,majorana16_smul,←lower_radial,majorana_chiral_lower_anti,Matrix.smul_mulVec]
 have H:star (-Complex.I)=Complex.I:=by simp
 rw [H,smul_neg,neg_smul]
def d3MW(u:MWfixed):MWfixed:=⟨d3CliffVolume16 *ᵥ u.val,by
 change majorana16 (d3CliffVolume16 *ᵥ u.val)=_
 rw [d3Cliff_real,MWfixed_condition]⟩
theorem d3_MW_square(u:MWfixed):d3MW (d3MW u)= -u:=by
 apply Subtype.ext
 change d3CliffVolume16 *ᵥ (d3CliffVolume16 *ᵥ u.val)= -u.val
 rw [Matrix.mulVec_mulVec,d3Cliff_square,Matrix.neg_mulVec,Matrix.one_mulVec]
lemma d3Kappa_block{L z:ℝ}(hL:0<L)(hz:0<z):
 (d3kappa L z).submatrix Sum.inl Sum.inl=(-Complex.I) • d3CliffVolume16:=by
 rw [d3_physical_projector hL hz]
 change -(aK rGamma)=_
 rw [d3CliffVolume16,smul_smul,show (-Complex.I)*(-Complex.I)=(-1:ℂ) by rw [neg_mul,mul_neg,neg_neg,Complex.I_mul_I],
     neg_one_smul]
/-- The real doublet κ action is (u,v)↦(Jv,−Ju), with no complex
conjugation shortcut in a non-real gamma basis. -/
theorem d3_real_pair_action{L z:ℝ}(hL:0<L)(hz:0<z)(u v:MWfixed):
 ((d3kappa L z).submatrix Sum.inl Sum.inl) *ᵥ MWjoin (u,v)=MWjoin (d3MW v,-d3MW u):=by
 rw [d3Kappa_block hL hz,Matrix.smul_mulVec]
 unfold MWjoin
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_smul]
 have H:(-Complex.I)*Complex.I=1:=by rw [neg_mul,Complex.I_mul_I,neg_neg]
 rw [H,one_smul,neg_smul]
 change -(Complex.I • (d3CliffVolume16 *ᵥ u.val))+
      d3CliffVolume16 *ᵥ v.val=
      d3CliffVolume16 *ᵥ v.val+Complex.I • (-(d3CliffVolume16 *ᵥ u.val))
 rw [smul_neg,add_comm]
theorem d3_real_pair_condition{L z:ℝ}(hL:0<L)(hz:0<z)(u v:MWfixed):
 ((d3kappa L z).submatrix Sum.inl Sum.inl) *ᵥ MWjoin (u,v)=MWjoin (u,v)↔
 d3MW v=u ∧ d3MW u= -v:=by
 rw [d3_real_pair_action hL hz]
 constructor
 · intro H
   have E:=MajoranaWeylDecomp.symm.injective H
   exact ⟨congrArg Prod.fst E,neg_eq_iff_eq_neg.mp (congrArg Prod.snd E)⟩
 · rintro ⟨A,B⟩
   rw [A,B,neg_neg]
#print axioms d3Cliff_square
#print axioms d3Cliff_real
#print axioms d3_real_pair_condition
end AdS5CFT4.SUSY.IIBSpin

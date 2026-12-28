import AdS5CFT4.SUSY.AdSKosmannSeedBrackets
/-! Actual seed chirality and one independent vector-field bracket
check of the geometric [P,K]=2ηD−2M normalization. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
def goodSeed(v:Seed):Prop:=rGamma *ᵥ v.1=v.1 ∧ rGamma *ᵥ v.2= -v.2
theorem p_preserves(i:Fin 4)(v:Seed)(h:goodSeed v):goodSeed (seedP i v):=by
 exact ⟨by simp [seedP],translation_seed_chiral i v.1 h.1⟩
theorem k_preserves(i:Fin 4)(v:Seed)(h:goodSeed v):goodSeed (seedK i v):=by
 exact ⟨special_seed_chiral i v.2 h.2,by simp [seedK]⟩
theorem d_preserves(v:Seed)(h:goodSeed v):goodSeed (seedD v):=by
 change rGamma *ᵥ ((1/2:ℂ) • v.1)=(1/2:ℂ) • v.1 ∧
   rGamma *ᵥ ((-1/2:ℂ) • v.2)= -((-1/2:ℂ) • v.2)
 rw [Matrix.mulVec_smul,Matrix.mulVec_smul,h.1,h.2,smul_neg]
 constructor <;>rfl
theorem l_preserves(i j:Fin 4)(v:Seed)(h:goodSeed v):goodSeed (seedL i j v):=
 lorentz_seed_chiral i j v.1 v.2 h.1 h.2
def seedWave(v:Seed)(x:Boundary)(z:ℝ):V4:=wave v.1 v.2 x z
theorem geometric_generators {L z:ℝ}(hL:0<L)(hz:0<z)(x:Boundary)(v:Seed)(hv:goodSeed v)(i j:Fin 4):
 actualLie L z (translation i) pJet (seedWave v x z) (waveDirection v.1 v.2 x z (translation i))
 =seedWave (seedP i v) x z ∧
 actualLie L z (special i (point x z)) (sJet i (point x z)) (seedWave v x z)
   (waveDirection v.1 v.2 x z (special i (point x z)))=seedWave (seedK i v) x z ∧
 actualLie L z (dilatation x z) dJet (seedWave v x z)
   (waveDirection v.1 v.2 x z (dilatation x z))=seedWave (seedD v) x z ∧
 actualLie L z (lorentz i j (point x z)) (lJet i j) (seedWave v x z)
   (waveDirection v.1 v.2 x z (lorentz i j (point x z)))=seedWave (seedL i j v) x z:=by
 refine ⟨translation_lift hL hz x v.1 v.2 i,special_lift hL hz i x v.1 v.2 hv.1 hv.2,?_,
   lorentz_lift hL hz i j x v.1 v.2⟩
 simpa [seedWave,seedD,RCLike.real_smul_eq_coe_smul (K:=ℂ),Complex.ofReal_div,Complex.ofReal_neg]
  using dilatation_lift hL hz x v.1 v.2
def coordinateBracket(X Y:XVec)(JX JY:JMat):XVec:=
 fun b=>∑a:Fin 5,(X a*JY a b-Y a*JX a b)
theorem coordinate_PK(i j:Fin 4)(q:XVec):
 coordinateBracket (translation i) (special j q) pJet (sJet j q)=
 (2*η i.castSucc*de i.castSucc j.castSucc:ℝ) • q-(2:ℝ) • lorentz i j q:=by
 ext b
 have H:coordinateBracket (translation i) (special j q) pJet (sJet j q) b=sJet j q i.castSucc b:=by
  unfold coordinateBracket translation pJet
  simp [de,ite_mul]
 rw [H]
 simp only [sJet,lorentz,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,de_symm i.castSucc b]
 linear_combination -2*q b*eta_delta i.castSucc j.castSucc
#print axioms p_preserves
#print axioms k_preserves
#print axioms d_preserves
#print axioms l_preserves
#print axioms geometric_generators
#print axioms coordinate_PK
end AdS5CFT4.SUSY.IIBSpin.Kosmann

import AdS5CFT4.SUSY.RankWallCount
import AdS5CFT4.SUSY.RankWallGaugino
/-! Complete physical real Poincare/conformal seed readout for
the selected finite-rank Nahm pole. The conformal seed has the
opposite Weyl chirality, opposite Majorana sign on its 16
components, and opposite four-gamma block sign. The rank is
finite arbitrary k+2; the singular wall is not treated as an
ordinary smooth configuration *at* z=0. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall
open SurfaceSUSY

theorem physical_PS(k:ℕ)(z:ℝ)(hz:0<z)(u v:V16):
 (majoranaC (left u)=left u ∧ majoranaC (right v)=right v ∧
 ∀t x y:ℝ,∀a b:Fin (k+2),rankP (k+2) z a b (left u)+rankS (k+2) t x y z a b (right v)=0)↔
 ∃a:WallMinus,∃p:WallPlus,u=a.val.val∧v=Complex.I • p.val.val:=by
 constructor
 · rintro ⟨hU,hV,E⟩
   have Uc:majorana16 u=u:=(Cpos_condition u).mp hU
   have Vc:majorana16 v= -v:=(Cneg_condition v).mp hV
   obtain ⟨U,V⟩:wallH *ᵥ left u= -left u ∧ wallH *ᵥ right v= -right v:=
    (actual_PS_iff k z hz _ _).mp E
   rw [H_left,←left_neg] at U
   rw [H_right,neg_inj] at V
   have Uh:=left_inj_real U
   have Vh:=right_inject V
   let a:MWfixed:=⟨u,Uc⟩
   let p:MWfixed:=⟨(-Complex.I) • v,opposite_MW v Vc⟩
   have Ph:p∈WallPlus:=by
    rw [wallPlus_cond];change wallH16 *ᵥ ((-Complex.I) • v)=(-Complex.I) • v
    rw [Matrix.mulVec_smul,Vh]
   refine ⟨⟨a,(wallMinus_cond a).mpr Uh⟩,⟨p,Ph⟩,rfl,?_⟩
   change v=Complex.I • ((-Complex.I) • v)
   rw [smul_smul,show Complex.I * -Complex.I=1 by rw [mul_neg,Complex.I_mul_I,neg_neg],one_smul]
 · rintro ⟨a,p,rfl,rfl⟩
   refine ⟨(Cpos_condition _).mpr (MWfixed_condition a.val),(Cneg_condition _).mpr (i_MW_opposite p.val),?_⟩
   apply (actual_PS_iff k z hz _ _).mpr
   constructor
   · rw [H_left,(wallMinus_cond a.val).mp a.property,left_neg]
   · rw [H_right,Matrix.mulVec_smul,(wallPlus_cond p.val).mp p.property]
#print axioms physical_PS
end AdS5CFT4.SUSY.IIBSpin.RankWall

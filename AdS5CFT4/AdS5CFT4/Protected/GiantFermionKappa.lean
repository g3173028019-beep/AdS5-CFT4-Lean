import AdS5CFT4.Protected.GiantFermionClifford

/-! The real doublet version of the original quadratic, zero-worldvolume-
field D3 action is an independent physical input (Gautason–van Muiden,
arXiv:2402.16779v3, §2.2). Here we actually reduce its kappa projection
using the earlier real IIB Clifford algebra and physical F5 contraction,
rather than choose a fermion mass by matching a desired spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFermion
open Matrix
open AdS5CFT4.SUSY.IIBSpin

lemma actual_maximal_kappa(L:ℝ)(hL:0<L)(P:M):
 giantKappa L 0 1 P (τ 0) (τ 1) (τ 2)=
 Complex.I • vol4:=by
 rw [giant_normalized hL (by norm_num) (by norm_num),giantTimeGamma]
 simp only [Complex.ofReal_zero,zero_smul,add_zero,Complex.ofReal_one,div_one]
 simp only [GALower,η,if_pos rfl,Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]
 unfold vol4 tLower T S GS
 -- The only oriented gamma volume used is the measured D3 pullback.
 rw [show (-GA 0 * oddS (τ 0) * oddS (τ 1) *
     oddS (τ 2)) =
     -GA 0*(oddS (τ 0)*oddS (τ 1)*oddS (τ 2)) by noncomm_ring,ss,es]
 simp

lemma maximal_volume_real:realOperator vol4:=by
 unfold vol4 tLower T S
 have H:realOperator (-GA 0):=by simpa using realOp_real_smul (-1) (GA 0) (realOp_GA 0)
 exact realOp_mul (realOp_mul (realOp_mul H (realOp_GS 0)) (realOp_GS 1)) (realOp_GS 2)

lemma maximal_volume_chiral:chirality*vol4=vol4*chirality:=by
 have H:chirality*(T*S 0)=(T*S 0)*chirality:=chirality_pair (Sum.inl 0) (Sum.inr 0)
 have J:chirality*(S 1*S 2)=(S 1*S 2)*chirality:=chirality_pair (Sum.inr 1) (Sum.inr 2)
 have E:vol4= -((T*S 0)*(S 1*S 2)):=by unfold vol4 tLower;noncomm_ring
 rw [E,mul_neg,neg_mul,←mul_assoc,H,mul_assoc,J,←mul_assoc]

def kappaReal(Θ:V32×V32):V32×V32:=(-(vol4 *ᵥ Θ.2),vol4 *ᵥ Θ.1)
def unprojected(Θ:V32×V32):V32×V32:=Θ-kappaReal Θ
def gaugeShift(Θ ξ:V32×V32):V32×V32:=Θ+ξ+kappaReal ξ

lemma max_vol_apply_twice(v:V32):vol4 *ᵥ (vol4 *ᵥ v)= -v:=by
 rw [Matrix.mulVec_mulVec,vol4_square,Matrix.neg_mulVec,Matrix.one_mulVec]

theorem real_kappa_square(Θ:V32×V32):kappaReal (kappaReal Θ)=Θ:=by
 simp [kappaReal,vol4_square,Matrix.mulVec_neg,Matrix.neg_mulVec]

theorem admissible_MW_gauge(Θ:V32×V32)(h1:majoranaC Θ.1=Θ.1)
 (h2:majoranaC Θ.2=Θ.2)(c1:chirality *ᵥ Θ.1=Θ.1)(c2:chirality *ᵥ Θ.2=Θ.2):
 ∃v:V32,majoranaC v=v ∧ chirality *ᵥ v=v ∧ gaugeShift Θ (0,-Θ.2)=(v,0):=by
 refine ⟨Θ.1+vol4 *ᵥ Θ.2,?_,?_,?_⟩
 · rw [majoranaC_add,maximal_volume_real _,h1,h2]
 · rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,maximal_volume_chiral,←Matrix.mulVec_mulVec,c1,c2]
 · apply Prod.ext <;>simp [gaugeShift,kappaReal,Matrix.mulVec_neg]

/-- First component of the projected original doublet equation,
 before introducing the co-rotating normal frame. The factor 1/2
 in the projector cancels in this homogeneous linear equation. -/
theorem real_RR_projected(f:ℝ)(v:V32)(h:chirality *ᵥ v=v)(Dv:V32):
 (unprojected (Dv,contractedRR f *ᵥ v)).1=
 Dv+((f/4:ℝ):ℂ) • ((T*normalB) *ᵥ v):=by
 simp only [unprojected,kappaReal,Prod.fst_sub,sub_neg_eq_add]
 rw [contracted_RR_Weyl f v h,Matrix.mulVec_smul,show va *ᵥ v= -(vs *ᵥ v) by rw [vs_on_positive v h,neg_neg]]
 -- Change the AdS slash to minus the sphere slash using chirality.
 rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,maximal_volume_vs,smul_neg,←neg_smul]
 congr 2
 push_cast
 ring

#print axioms actual_maximal_kappa
#print axioms admissible_MW_gauge
#print axioms real_RR_projected
end AdS5CFT4.Protected.GiantFermion

import AdS5CFT4.SUSY.SchurIIBMovingVolume
/-! In the explicit rotating tangent coframe, the original IIB
gravitino gamma and F5 operators retain their checked orientation.
A finite superposition of the actual product seed spinors therefore
solves every local orthonormal equation at all real sphere points
covered by the rotor chart. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin
def rrAt(L:ℝ)(x:Vec):M32:=
 (Complex.I/(2*(L:ℂ))) • (va+(GSAt x 0*GSAt x 1*GSAt x 2*GSAt x 3*GSAt x 4))
theorem rrAt_same{L:ℝ}(hL:0<L)(x:Vec)(h:inner x x=1)(hx:1+x 0≠0):
 rrAt L x=rrPhysical (4/L):=by
 rw [rrAt,GSAt_volume x h hx,rr_physical_normalized hL,rrUnit,smul_smul]
 congr 1;ring
theorem rrSAt_action{L:ℝ}(hL:0<L)(x:Vec)(h:inner x x=1)(hx:1+x 0≠0)
 (i:Fin 5)(u v:V4):
 rrAt L x *ᵥ (GSAt x i *ᵥ left (tens u v))=
 (Complex.I/(L:ℂ)) • left (tens (τat x i *ᵥ u) v):=by
 rw [rrAt_same hL x h hx,GSAt,oddS_left,rr_physical_normalized hL,Matrix.smul_mulVec,Matrix.mulVec_smul,rr_right]
 simp [smul_smul,smul_neg,neg_smul,div_eq_mul_inv,mul_comm]
def killSAt(L:ℝ)(x:Vec)(i:Fin 5)(u v du:V4):V32:=
 left (tens du v)+(1/2:ℂ) • (rrAt L x *ᵥ (GSAt x i *ᵥ left (tens u v)))
theorem tensor_KSE_patch{L z:ℝ}(hL:0<L)(hz:0<z)(y:Vec)(h:inner y y=1)(hy:1+y 0≠0)
 (u a:V4)(x:Boundary)(i:Fin 5):
 killA L i u (seedWave a x z) (seedJet L a x z i)=0 ∧
 killSAt L y i u (seedWave a x z) (sphereJetAt L y u i)=0:=by
 refine ⟨(tensor_KSE hL hz u a x i).1,?_⟩
 rw [killSAt,rrSAt_action hL y h hy i u (seedWave a x z),sphereJetAt_KSE,tens_smul_left,left_smul,smul_smul,←add_smul]
 have E:(-Complex.I)/(2*(L:ℂ))+1/2*(Complex.I/(L:ℂ))=0:=by ring
 rw [E,zero_smul]
def packedSAt(L:ℝ)(f:V16)(x:Boundary)(z:ℝ)(y:Vec)(j:Fin 5):V32:=
 ∑i,left (tens (sphereJetAt L y (sphereBasis i) j) (seedWave (seedRow f i) x z))
theorem packed_sphere_patch{L z:ℝ}(hL:0<L)(hz:0<z)(f:V16)(x:Boundary)(y:Vec)(h:inner y y=1)(hy:1+y 0≠0)(j:Fin 5):
 packedSAt L f x z y j+(1/2:ℂ) • (rrAt L y *ᵥ (GSAt y j *ᵥ packed f x z))=0:=by
 unfold packedSAt packed
 simp_rw [Matrix.mulVec_sum,Finset.smul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_eq_zero;intro i hi
 exact (tensor_KSE_patch hL hz y h hy (sphereBasis i) (seedRow f i) x j).2
#print axioms rrAt_same
#print axioms tensor_KSE_patch
#print axioms packed_sphere_patch
end AdS5CFT4.SUSY.IIBSpin

import AdS5CFT4.SUSY.BoundaryFreeFermionProjector
import AdS5CFT4.SUSY.BoundaryFreeTangentThird
import AdS5CFT4.SUSY.BoundaryFreeScalarStress
import Mathlib.Analysis.Matrix.Normed
/-! Actual projected boundary spinor from the previously derived
image: the three boundary derivatives of G_N give its numerator,
and all first/second derivatives are taken on those same
functions. Axial readout is evaluation at separated q=(r,0,0). -/
noncomputable section
open Matrix BigOperators
open scoped Matrix.Norms.Elementwise
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin
def gamma3(i:Fin 3):M32:=euGamma i.castSucc
def fB(q:Fin 3→ℝ):M32:=∑i:Fin 3,(-gGrad q i:ℝ) • (fermP 1*gamma3 i)
def fBD(q:Fin 3→ℝ)(j:Fin 3):M32:=∑i:Fin 3,(-gHess q i j:ℝ) • (fermP 1*gamma3 i)
def fBDD(q:Fin 3→ℝ)(j k:Fin 3):M32:=∑i:Fin 3,(-gThird q i j k:ℝ) • (fermP 1*gamma3 i)
theorem actual_fBD(q:Fin 3→ℝ)(h:norm3 q≠0)(j:Fin 3):
 HasDerivAt (fun t=>fB (Function.update q j t)) (fBD q j) (q j):=by
 unfold fB fBD
 apply HasDerivAt.fun_sum
 intro i _
 exact ((actual_gHess q h i j).neg).smul_const _
theorem actual_fBDD(q:Fin 3→ℝ)(h:norm3 q≠0)(j k:Fin 3):
 HasDerivAt (fun t=>fBD (Function.update q k t) j) (fBDD q j k) (q k):=by
 unfold fBD fBDD
 apply HasDerivAt.fun_sum
 intro i _
 exact ((actual_gThird q h i j k).neg).smul_const _
def flat3(q:Fin 3→ℝ):Fin 4→ℝ:=Fin.lastCases 0 q
lemma flat_norm(q:Fin 3→ℝ):norm4 (flat3 q)=norm3 q:=by
 unfold norm4 norm3 flat3
 rw [Fin.sum_univ_castSucc]
 have F:Fin.lastCases (motive:=fun _:Fin 4=>ℝ) 0 q (3:Fin 4)=0:=Fin.lastCases_last
 simp [F]
lemma flat_slash(q:Fin 3→ℝ):euSlash (flat3 q)=∑i:Fin 3,(q i:ℂ) • gamma3 i:=by
 unfold euSlash flat3 gamma3
 rw [Fin.sum_univ_castSucc]
 have F:Fin.lastCases (motive:=fun _:Fin 4=>ℝ) 0 q (3:Fin 4)=0:=Fin.lastCases_last
 simp [F]
theorem actual_boundary_kernel_read(q:Fin 3→ℝ)(h:norm3 q≠0):
 fB q=fermP 1*spinImage (flat3 q) (0:Fin 4→ℝ):=by
 have H:(flat3 q) 3=0:=rfl
 rw [actual_boundary_spin _ _ H,sub_zero,spinKernel,flat_norm,flat_slash]
 have B:fermP 1*(1+Janus.B2)=(2:ℂ) • fermP 1:=by
  unfold fermP
  rw [mul_assoc]
  have E:gateP*(1+Janus.B2)=(2:ℂ) • gateP:=by
   unfold gateP
   simp only [smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,Janus.B2sq,smul_add,smul_smul]
   module
  rw [E,mul_smul_comm]
 rw [←mul_assoc,B,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.mul_sum,Finset.smul_sum]
 unfold fB gGrad
 simp only [mul_smul_comm,smul_smul,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 apply Finset.sum_congr rfl;intro i _
 congr 1
 push_cast
 change (-(-4*(c4:ℂ)*(q i:ℂ)/(norm3 q:ℂ)^2)) = (2:ℂ)*(2*(c4:ℂ)/(norm3 q:ℂ)^2)*(q i:ℂ)
 ring
def slope(i:Fin 3):ℝ:=if i=0 then -3 else 1
def hessMatrix(i j:Fin 3):M32:=
 (-4:ℂ) • ((if i=0 then 1 else 0) • gamma3 j+(if j=0 then 1 else 0) • gamma3 i+
    (if i=j then 1 else 0) • gamma3 0)
  +(24:ℂ) • ((if i=0∧j=0 then 1 else 0) • gamma3 0)
#print axioms actual_fBD
#print axioms actual_fBDD
#print axioms actual_boundary_kernel_read
end AdS5CFT4.SUSY.BoundaryFree

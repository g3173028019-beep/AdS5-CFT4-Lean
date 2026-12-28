import AdS5CFT4.SUSY.PWMMFrame
import AdS5CFT4.SUSY.CylinderSpinRotor
/-! Physical ten-dimensional Majorana--Weyl fermion on R×S³
in the actual right-invariant orthonormal spin frame.  Its constant
sphere components do not have zero spin-covariant derivative.
The original four-dimensional kinetic Dirac contraction is measured:
Γ⁰∂t + (3/(2R))Γ¹Γ²Γ³, i.e. μ/4 in PWMM normalization.
No independent fermionic mass is inserted. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.PWMM
open Dyon Cylinder
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion RealInnerProductSpace
abbrev ER:=AdS5CFT4.SUSY.PWMM.E
def omega(R:ℝ)(q:H)(i j k:Fin 3):ℝ:=
 AdS5CFT4.SUSY.Cylinder.spatialInner R (ER R j q)
 (tangentProjection q (fderiv ℝ (ER R k) q (ER R i q)))
lemma actual_omega(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(i j k:Fin 3):
 omega R q i j k=(-1/R)*eps i k j:=
 AdS5CFT4.SUSY.Cylinder.radius_omega R hr false hq i j k
def spin(R:ℝ)(q:H)(i:Fin 3):M32:=
 (1/4:ℂ) • ∑j:Fin 3,∑k:Fin 3,(omega R q i j k:ℂ) • (sp j*sp k)
theorem actual_spin(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(i:Fin 3):
 spin R q i=((1/(2*R):ℝ):ℂ) • (sp i*vol):=by
 have E:spin R q i=spinConnection R (-1) i:=by
  unfold spin spinConnection connectionCore
  simp_rw [actual_omega R hr hq]
  push_cast
  simp_rw [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  congr 1
  field_simp [show (R:ℂ)≠0 by exact_mod_cast hr] <;>ring
 rw [E,actual_spin_connection R (-1) hr]
 norm_num
def fermionMass(R:ℝ):ℝ:=3/(2*R)
theorem actual_mass_matrix(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1):
 (∑i:Fin 3,sp i*spin R q i)=(fermionMass R:ℂ) • vol:=by
 simp_rw [actual_spin R hr hq,mul_smul_comm,←mul_assoc,sp_sq,one_mul]
 rw [Fin.sum_univ_three,←add_smul,←add_smul]
 congr 1
 unfold fermionMass
 push_cast
 ring
def freeDirac(R:ℝ)(q:H)(u v:V32):V32:=
 Cylinder.T*ᵥ v+∑i:Fin 3,sp i*ᵥ (fderiv ℝ (fun _:H=>u) q (ER R i q)+spin R q i*ᵥ u)
theorem actual_free_dirac(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(u v:V32):
 freeDirac R q u v=Cylinder.T*ᵥ v+(fermionMass R:ℂ) • (vol*ᵥ u):=by
 unfold freeDirac
 have D:∀i:Fin 3,fderiv ℝ (fun _:H=>u) q (ER R i q)=0:=by intro i;simp
 simp only [D,zero_add,Matrix.mulVec_mulVec,←Matrix.sum_mulVec,actual_mass_matrix R hr hq,Matrix.smul_mulVec]
lemma clock_mass_identity:Cylinder.T*rotorGen= -vol:=by unfold rotorGen;rw [←mul_assoc,T_sq,neg_mul,one_mul]
theorem free_on_shell(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(t:ℝ)(u:V32):
 freeDirac R q (Cylinder.wave (fermionMass R) t u)
 (fermionMass R • (rotorGen*ᵥ Cylinder.wave (fermionMass R) t u))=0:=by
 rw [actual_free_dirac R hr hq,Matrix.mulVec_smul,Matrix.mulVec_mulVec,clock_mass_identity,Matrix.neg_mulVec]
 rw [smul_neg,RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal,neg_add_cancel]
theorem actual_free_solution(R t:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(u:V32)
 (hm:majoranaC u=u)(hw:chirality*ᵥ u=u):
 (∀j:S32,HasDerivAt (fun x=>Cylinder.wave (fermionMass R) x u j)
 ((fermionMass R • (rotorGen*ᵥ Cylinder.wave (fermionMass R) t u)) j) t)∧
 freeDirac R q (Cylinder.wave (fermionMass R) t u)
 (fermionMass R • (rotorGen*ᵥ Cylinder.wave (fermionMass R) t u))=0∧
 majoranaC (Cylinder.wave (fermionMass R) t u)=Cylinder.wave (fermionMass R) t u∧
 chirality*ᵥ Cylinder.wave (fermionMass R) t u=Cylinder.wave (fermionMass R) t u:=
 ⟨actual_time_Jet _ _ _,free_on_shell R hr hq t u,wave_Majorana _ _ _ hm,wave_chiral _ _ _ hw⟩
#print axioms actual_spin
#print axioms actual_mass_matrix
#print axioms actual_free_dirac
#print axioms actual_free_solution
end AdS5CFT4.SUSY.IIBSpin.PWMM

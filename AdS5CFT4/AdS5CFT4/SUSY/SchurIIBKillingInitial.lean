import AdS5CFT4.SUSY.SchurIIBKillingPhysical
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
/-! All 16 complex initial components of the chiral IIB Killing
spinor at a regular product basepoint are realized by the actual
AdS Poincare/conformal and intrinsic sphere seed solutions.
This is the component count of the original flux KSE, not a count
of unrelated postulated CFT operators. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
def seedWave(a:V4)(x:Boundary)(z:ℝ):V4:=wave (pPlus a) (pMinus a) x z
def coordJet(a:V4)(x:Boundary)(z:ℝ)(i:Fin 5):V4:=
 Fin.lastCases (dRad (pPlus a) (pMinus a) x z)
   (fun j=>(z^(-1/2:ℝ):ℝ) • (gLower j.castSucc *ᵥ pPlus a)) i
def seedJet(L:ℝ)(a:V4)(x:Boundary)(z:ℝ)(i:Fin 5):V4:=
 aJet L z i (seedWave a x z) (coordJet a x z i)
lemma coord_rad(a:V4)(x:Boundary)(z:ℝ):
 coordJet a x z rid=dRad (pPlus a) (pMinus a) x z:=Fin.lastCases_last
lemma coord_boundary(a:V4)(x:Boundary)(z:ℝ)(i:Fin 4):
 coordJet a x z i.castSucc=(z^(-1/2:ℝ):ℝ) • (gLower i.castSucc *ᵥ pPlus a):=by simp [coordJet]
theorem seedJet_formula{L z:ℝ}(hL:0<L)(hz:0<z)(a:V4)(x:Boundary)(i:Fin 5):
 seedJet L a x z i=(1/(2*(L:ℂ))) • (gLower i *ᵥ seedWave a x z):=by
 unfold seedJet seedWave
 refine Fin.lastCases ?_ (fun j=>?_) i
 · change aJet L z rid (wave (pPlus a) (pMinus a) x z) (coordJet a x z rid)=_
   rw [coord_rad]
   exact radial_phys _ _ _ hL hz (pPlus_eig a) (pMinus_eig a)
 · rw [coord_boundary]
   exact boundary_phys _ _ _ hL hz j (pPlus_eig a) (pMinus_eig a)
theorem tensor_KSE{L z:ℝ}(hL:0<L)(hz:0<z)(u a:V4)(x:Boundary)(i:Fin 5):
 killA L i u (seedWave a x z) (seedJet L a x z i)=0 ∧
 killS L i u (seedWave a x z) (sphereJet L u i)=0:=
 ⟨killA_vanish hL _ _ _ _ (seedJet_formula hL hz a x i),
  killS_vanish hL _ _ _ _ (sphere_phys hL u i)⟩
def seedRow(f:V16)(i:SchurKK.Spin):V4:=fun j=>f (i,j)
def sphereBasis(i:SchurKK.Spin):V4:=fun j=>if j=i then 1 else 0
def packed(f:V16)(x:Boundary)(z:ℝ):V32:=
 ∑i,left (tens (sphereBasis i) (seedWave (seedRow f i) x z))
def packedA(L:ℝ)(f:V16)(x:Boundary)(z:ℝ)(j:Fin 5):V32:=
 ∑i,left (tens (sphereBasis i) (seedJet L (seedRow f i) x z j))
def packedS(L:ℝ)(f:V16)(x:Boundary)(z:ℝ)(j:Fin 5):V32:=
 ∑i,left (tens (sphereJet L (sphereBasis i) j) (seedWave (seedRow f i) x z))
theorem packed_adS{L z:ℝ}(hL:0<L)(hz:0<z)(f:V16)(x:Boundary)(j:Fin 5):
 packedA L f x z j+(1/2:ℂ) • (rrPhysical (4/L) *ᵥ (GALower j *ᵥ packed f x z))=0:=by
 unfold packedA packed
 simp_rw [Matrix.mulVec_sum,Finset.smul_sum,←Finset.sum_add_distrib]
 have E(i:SchurKK.Spin):killA L j (sphereBasis i) (seedWave (seedRow f i) x z)
    (seedJet L (seedRow f i) x z j)=0:=(tensor_KSE hL hz _ _ x j).1
 apply Finset.sum_eq_zero
 intro i hi
 exact E i
theorem packed_sphere{L z:ℝ}(hL:0<L)(hz:0<z)(f:V16)(x:Boundary)(j:Fin 5):
 packedS L f x z j+(1/2:ℂ) • (rrPhysical (4/L) *ᵥ (GS j *ᵥ packed f x z))=0:=by
 unfold packedS packed
 simp_rw [Matrix.mulVec_sum,Finset.smul_sum,←Finset.sum_add_distrib]
 have E(i:SchurKK.Spin):killS L j (sphereBasis i) (seedWave (seedRow f i) x z)
    (sphereJet L (sphereBasis i) j)=0:=(tensor_KSE hL hz _ _ x j).2
 apply Finset.sum_eq_zero
 intro i hi
 exact E i
theorem packed_base(f:V16):packed f 0 1=left f:=by
 unfold packed seedWave
 simp_rw [full_initial]
 ext p
 rcases p with i|i
 · simp [left,tens,sphereBasis,seedRow,Finset.sum_apply,ite_mul]
 · simp [left,Finset.sum_apply]
theorem all_initial:Function.Injective (fun f:V16=>packed f 0 1):=by
 intro f g H
 change packed f 0 1=packed g 0 1 at H
 rw [packed_base,packed_base] at H
 ext p
 exact congrFun H (Sum.inl p)
theorem real_initial_dim:Module.finrank ℝ V16=32:=by
 rw [Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex,Fintype.card_prod,Fintype.card_sum]
#print axioms tensor_KSE
#print axioms packed_adS
#print axioms packed_sphere
#print axioms all_initial
#print axioms real_initial_dim
end AdS5CFT4.SUSY.IIBSpin

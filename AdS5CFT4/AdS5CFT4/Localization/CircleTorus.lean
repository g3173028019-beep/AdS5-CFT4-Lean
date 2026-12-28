import AdS5CFT4.Localization.CircleDualPhoton
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
/-! # The actual two-periodic-scalar metric and geometric SL(2,Z)
The dual-photon and Wilson phase both have the 2π periods checked
in CircleWilsonHolonomy. The real Lorentz pullback metric on their
local derivatives is |dσ−τ dϕ|²/(2π L Im τ). τ=θ/(2π)+2π i/e4²
uses the unit Abelian charge convention, equivalent to
τ₂=4π/gYM². Every integer determinant-one change of angle
coordinates preserves the period lattice and this genuine
metric, using the actual Möbius action on ℍ. This is the
geometric action in the selected Abelian compactification,
not a proof of electric-magnetic duality of all 4d SYM.
-/
noncomputable section
open Real Complex UpperHalfPlane ModularGroup Matrix Finset
open scoped MatrixGroups
namespace AdS5CFT4.Localization.CircleTorus
open CircleReduction CircleDualPhoton

def physicalTau(e4 θ:ℝ)(E:0<e4):ℍ:=
  ⟨⟨θ/(2*Real.pi),2*Real.pi/e4⟩,by positivity⟩
def complexAngle(z:ℍ)(w s:V3)(i:Fin 3):ℂ:=(s i:ℂ)-(z:ℂ)*(w i:ℂ)
def torusNorm(z:ℍ)(w s:V3):ℝ:=
  ∑i:Fin 3,eta3 i*Complex.normSq (complexAngle z w s i)/z.im
def torusMetric(L:ℝ)(z:ℍ)(w s:V3):ℝ:=torusNorm z w s/(2*Real.pi*L)
theorem physical_norm(e4 θ:ℝ)(E:0<e4)(w s:V3):
    torusNorm (physicalTau e4 θ E) w s=
      (norm3 (combined θ w s)+(2*Real.pi/e4)^2*norm3 w)/(2*Real.pi/e4):=by
  unfold torusNorm complexAngle physicalTau
  simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    norm3_explicit,Fin.sum_univ_succ,eta3,combined]
  field_simp [E.ne',Real.pi_ne_zero]
  <;>ring

theorem actual_metric{e4 L:ℝ}(E:0<e4)(L0:0<L)(θ:ℝ)(w s:V3)(u:gradients):
    dualLag (reducedCoupling e4 L) L θ w s u=
      -scalar3 u/(2*reducedCoupling e4 L)-torusMetric L (physicalTau e4 θ E) w s/2:=by
  unfold dualLag torusMetric
  rw [physical_norm]
  unfold reducedCoupling
  field_simp [E.ne',L0.ne',Real.pi_ne_zero]
  <;>ring

def transPhi(A:SL(2,ℤ))(w s:V3):V3:=fun i↦(A 1 0:ℝ)*s i+(A 1 1:ℝ)*w i
def transSigma(A:SL(2,ℤ))(w s:V3):V3:=fun i↦(A 0 0:ℝ)*s i+(A 0 1:ℝ)*w i
theorem determinant_one(A:SL(2,ℤ)):
    (A 0 0:ℂ)*(A 1 1:ℂ)-(A 0 1:ℂ)*(A 1 0:ℂ)=1:=by
  have H:=Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at H
  exact_mod_cast H
theorem geometric_transform(A:SL(2,ℤ))(z:ℍ)(w s:V3)(i:Fin 3):
    complexAngle (A • z) (transPhi A w s) (transSigma A w s) i=
      complexAngle z w s i/(UpperHalfPlane.denom A z):=by
  have D:UpperHalfPlane.denom A z=(A 1 0:ℂ)*(z:ℂ)+(A 1 1:ℂ):=by simp [ModularGroup.denom_apply]
  have N:((A 1 0:ℂ)*(z:ℂ)+(A 1 1:ℂ))≠0:=by rw [←D];exact UpperHalfPlane.denom_ne_zero A z
  have H:((A • z:ℍ):ℂ)=((A 0 0:ℂ)*(z:ℂ)+(A 0 1:ℂ))/((A 1 0:ℂ)*(z:ℂ)+(A 1 1:ℂ)):=by
    simpa [algebraMap_int_eq] using (UpperHalfPlane.coe_specialLinearGroup_apply A z)
  unfold complexAngle transPhi transSigma
  rw [D,H]
  push_cast
  apply (eq_div_iff N).2
  rw [sub_mul]
  have K:(((A 0 0:ℂ)*(z:ℂ)+(A 0 1:ℂ))/((A 1 0:ℂ)*(z:ℂ)+A 1 1)*
      ((A 1 0:ℂ)*s i+(A 1 1:ℂ)*w i))*((A 1 0:ℂ)*(z:ℂ)+A 1 1)=
      ((A 0 0:ℂ)*(z:ℂ)+A 0 1)*((A 1 0:ℂ)*s i+(A 1 1:ℂ)*w i):=by
    calc _ = (((A 0 0:ℂ)*(z:ℂ)+(A 0 1:ℂ))/((A 1 0:ℂ)*(z:ℂ)+A 1 1)*((A 1 0:ℂ)*(z:ℂ)+A 1 1))*
        ((A 1 0:ℂ)*s i+(A 1 1:ℂ)*w i) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ N]
  rw [K]
  linear_combination ((s i:ℂ)-(z:ℂ)*w i)*(determinant_one A)
theorem genuine_invariance(A:SL(2,ℤ))(L:ℝ)(z:ℍ)(w s:V3):
    torusMetric L (A • z) (transPhi A w s) (transSigma A w s)=torusMetric L z w s:=by
  unfold torusMetric torusNorm
  simp_rw [geometric_transform,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_div]
  have N:0<Complex.normSq (UpperHalfPlane.denom A z):=Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero A z)
  congr 1
  apply sum_congr rfl;intro i _
  field_simp [N.ne',z.im_pos.ne']
  <;>ring

/-- Actual integer change of the period lattice, not just Lie algebra. -/
abbrev PeriodLattice:=Fin 2→ℤ
abbrev AnglePair:=Fin 2→ℝ
def transPair(A:SL(2,ℤ))(x:AnglePair):AnglePair:=
  ((A:Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)).mulVec x
def periodVector(n:PeriodLattice):AnglePair:=fun i↦2*Real.pi*n i
def transLattice(A:SL(2,ℤ))(n:PeriodLattice):PeriodLattice:=
  (A:Matrix (Fin 2) (Fin 2) ℤ).mulVec n
theorem lattice_periods(A:SL(2,ℤ))(x:AnglePair)(n:PeriodLattice):
    transPair A (x+periodVector n)=transPair A x+periodVector (transLattice A n):=by
  funext i
  fin_cases i <;> simp [transPair,transLattice,periodVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> push_cast <;>ring
theorem actual_lattice_inverse(A:SL(2,ℤ))(v:PeriodLattice):
    transLattice A⁻¹ (transLattice A v)=v:=by
  unfold transLattice
  rw [Matrix.mulVec_mulVec,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec]
theorem lattice_equivalence(A:SL(2,ℤ)):Function.Bijective (transLattice A):=by
  refine ⟨fun x y H↦?_,fun y↦⟨transLattice A⁻¹ y,?_⟩⟩
  · rw [←actual_lattice_inverse A x,←actual_lattice_inverse A y,H]
  · simpa using actual_lattice_inverse A⁻¹ y

#print axioms physical_norm
#print axioms actual_metric
#print axioms geometric_transform
#print axioms genuine_invariance
#print axioms lattice_periods
#print axioms lattice_equivalence
end AdS5CFT4.Localization.CircleTorus

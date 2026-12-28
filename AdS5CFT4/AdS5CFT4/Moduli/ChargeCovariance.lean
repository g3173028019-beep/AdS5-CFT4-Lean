import AdS5CFT4.Moduli.DStringFlux
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-! Frame-aware charge covariance of the classical D1+F1 tension.
Use the actual SL(2,Z) action on the axion/dilaton upper half-plane
together with the integral charge doublet; this is a kinematical covariance
and not the spectrum or a proof of Montonen–Olive duality. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

/-- Minus sign matches the +qχe term of the D1 Wess–Zumino action above. -/
def chargePeriod (p q : ℤ) (τ : ℍ) : ℂ := (p:ℂ) - (q:ℂ)*(τ:ℂ)

/-- Squared Einstein-frame tension in units of T_F²: |p−qτ|²/Im τ.
String-frame T²/T_F² is |p−qτ|² and is modular-covariant, not invariant. -/
def einsteinTensionSq (p q : ℤ) (τ : ℍ) : ℝ := Complex.normSq (chargePeriod p q τ) / τ.im

theorem normSq_chargePeriod (p q : ℤ) (τ : ℍ) :
    Complex.normSq (chargePeriod p q τ) = stringFactorSq p q τ.re τ.im := by
  simp [chargePeriod,stringFactorSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem transformed_period (M : SL(2,ℤ)) (p q : ℤ) (τ : ℍ) :
    chargePeriod (M 0 0*p + M 0 1*q) (M 1 0*p + M 1 1*q) (M • τ) =
      chargePeriod p q τ / denom M τ := by
  let a : ℂ := M 0 0
  let b : ℂ := M 0 1
  let c : ℂ := M 1 0
  let d : ℂ := M 1 1
  have detZ : M 0 0*M 1 1-M 0 1*M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using M.det_coe
  have hdet : a*d-b*c=1 := by unfold a b c d; exact_mod_cast detZ
  have hd : c*(τ:ℂ)+d ≠ 0 := by
    simpa only [ModularGroup.denom_apply,Complex.ofReal_intCast] using denom_ne_zero (M : GL (Fin 2) ℝ) τ
  have hfrac : ((M • τ : ℍ) : ℂ) = (a*(τ:ℂ)+b)/(c*(τ:ℂ)+d) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [a,b,c,d]
  simp only [chargePeriod,Int.cast_add,Int.cast_mul,hfrac,ModularGroup.denom_apply,Complex.ofReal_intCast]
  change a*(p:ℂ)+b*(q:ℂ) - (c*(p:ℂ)+d*(q:ℂ))* ((a*τ+b)/(c*τ+d)) =
    ((p:ℂ)-(q:ℂ)*(τ:ℂ))/(c*τ+d)
  field_simp
  linear_combination ((p:ℂ)-(q:ℂ)*(τ:ℂ))*hdet

theorem einstein_tension_SL2Z (M : SL(2,ℤ)) (p q : ℤ) (τ : ℍ) :
    einsteinTensionSq (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ) =
      einsteinTensionSq p q τ := by
  rw [einsteinTensionSq, transformed_period, Complex.normSq_div,
    ModularGroup.im_smul_eq_div_normSq, einsteinTensionSq]
  have hn : Complex.normSq (denom M τ) ≠ 0 :=
    (Complex.normSq_pos.mpr (denom_ne_zero _ _)).ne'
  field_simp [hn]

/-- This squares the *derived physical Legendre extremal value*, rather
than postulating a modular-invariant function in place of the DBI action. -/
theorem fixed_flux_to_duality_factor (p q : ℤ) (hq : q ≠ 0) (τ : ℍ) :
    IsGreatest ((fluxHamiltonian p q τ.re τ.im) '' Set.Ioo (-1:ℝ) 1)
      (Real.sqrt (τ.im * einsteinTensionSq p q τ)) := by
  have h : τ.im * einsteinTensionSq p q τ = stringFactorSq p q τ.re τ.im := by
    rw [einsteinTensionSq,← normSq_chargePeriod]
    field_simp [τ.im_pos.ne']
  rw [h]
  exact dbi_fixed_charge_tension hq _ τ.im_pos

#print axioms einstein_tension_SL2Z
#print axioms fixed_flux_to_duality_factor
end AdS5CFT4.Moduli

import AdS5CFT4.SUSY.CompactMixedLengthEigenbasis
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Absolute thermal trace majorant of the actual finite-color
one-loop compact mixed Hilbert spectrum, with length fugacity.
Fixed rank controls the analytic coupling domain through the
linear energy and polynomial multiplicity bounds. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def lengthEnergyCap(N:ℕ):ℝ:=4*(N:ℝ)^2
lemma lengthEnergyCap_pos{N:ℕ}(hN:0<N):0<lengthEnergyCap N:=by
  unfold lengthEnergyCap
  have H:0<(N:ℝ):=by exact_mod_cast hN
  positivity

def lengthThermalLayer(N:ℕ)(β:ℝ)(l:ℕ)(z:ℂ):ℂ:=
  ∑i:Fin (physicalDim N l),Complex.exp (-((β*(l:ℝ):ℝ):ℂ)-z*((actualLengthSpectrum N l).energy i:ℂ))

def couplingHalfplane(N:ℕ)(β η:ℝ):Set ℂ:={z|-(β-η)/lengthEnergyCap N<z.re}

def lengthThermalMajor(N:ℕ)(η:ℝ)(l:ℕ):ℝ:=
  (2:ℝ)^(N^2)*((l:ℝ)+1)^(N^2)*Real.exp (-η*(l:ℝ))

lemma layer_cell_bound{N:ℕ}(hN:0<N)(β η:ℝ)(hη:η≤β)(l:ℕ)
    (z:ℂ)(hz:z∈couplingHalfplane N β η)(i:Fin (physicalDim N l)):
    ‖Complex.exp (-((β*(l:ℝ):ℝ):ℂ)-z*((actualLengthSpectrum N l).energy i:ℂ))‖≤Real.exp (-η*(l:ℝ)):=by
  let e:ℝ:=(actualLengthSpectrum N l).energy i
  have E:0≤e∧e≤lengthEnergyCap N*l:=actual_spectral_linear_bounds hN l i
  have P:=lengthEnergyCap_pos hN
  have Q:0≤(β-η)/lengthEnergyCap N:=div_nonneg (sub_nonneg.mpr hη) P.le
  have Z:-(β-η)/lengthEnergyCap N<z.re:=hz
  rw [neg_div] at Z
  rw [Complex.norm_exp]
  simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero]
  change Real.exp (-(β*(l:ℝ))-z.re*e)≤_
  apply Real.exp_le_exp.mpr
  have A:=mul_le_mul_of_nonneg_right (show -z.re≤(β-η)/lengthEnergyCap N by linarith) E.1
  have B:=mul_le_mul_of_nonneg_left E.2 Q
  have C:(β-η)/lengthEnergyCap N*(lengthEnergyCap N*(l:ℝ))=(β-η)*(l:ℝ):=by field_simp [P.ne']
  rw [C] at B
  linarith

theorem actual_layer_major{N:ℕ}(hN:0<N)(β η:ℝ)(hη:η≤β)(l:ℕ)
    (z:ℂ)(hz:z∈couplingHalfplane N β η):
    ‖lengthThermalLayer N β l z‖≤lengthThermalMajor N η l:=by
  unfold lengthThermalLayer lengthThermalMajor
  calc
    _≤∑i:Fin (physicalDim N l),‖Complex.exp (-((β*(l:ℝ):ℝ):ℂ)-z*((actualLengthSpectrum N l).energy i:ℂ))‖:=
      norm_sum_le _ _
    _≤∑i:Fin (physicalDim N l),Real.exp (-η*(l:ℝ)):=Finset.sum_le_sum fun i _=>layer_cell_bound hN β η hη l z hz i
    _=(physicalDim N l:ℝ)*Real.exp (-η*(l:ℝ)):=by simp [Finset.sum_const,nsmul_eq_mul]
    _≤_:=by
      have E: (physicalDim N l:ℝ)≤(2:ℝ)^(N^2)*((l:ℝ)+1)^(N^2):=by
        exact_mod_cast actual_physical_dim_bound N l
      exact mul_le_mul_of_nonneg_right E (Real.exp_pos _).le

theorem actual_length_major_summable(N:ℕ)(η:ℝ)(hη:0<η):Summable (lengthThermalMajor N η):=by
  have H:‖Real.exp (-η)‖<1:=by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have T:=summable_pow_mul_geometric_of_norm_lt_one (N^2) H
  have S:=T.comp_injective Nat.succ_injective
  have K:=S.mul_left ((2:ℝ)^(N^2)/Real.exp (-η))
  convert K using 1
  funext l
  simp only [lengthThermalMajor,Function.comp_apply,Nat.cast_succ,pow_succ]
  rw [show Real.exp (-η*(l:ℝ))=Real.exp (-η)^l by rw [←Real.exp_nat_mul];congr 1;ring]
  field_simp [Real.exp_ne_zero]

#print axioms actual_layer_major
#print axioms actual_length_major_summable
end AdS5CFT4.SUSY.CompactMixed

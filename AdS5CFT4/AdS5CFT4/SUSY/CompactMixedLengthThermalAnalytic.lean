import AdS5CFT4.SUSY.CompactMixedLengthThermalMajor
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
/-! The actual finite-color length-weighted one-loop thermal trace
is holomorphic in a nonempty coupling half-plane. This is not an
assumption of convergence of the perturbative all-loop SYM trace. -/
noncomputable section
open BigOperators Set
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def actualLengthThermal(N:ℕ)(β:ℝ)(z:ℂ):ℂ:=∑'l:ℕ,lengthThermalLayer N β l z

lemma couplingHalfplane_open(N:ℕ)(β η:ℝ):IsOpen (couplingHalfplane N β η):=
  isOpen_lt continuous_const Complex.continuous_re

lemma thermal_layer_entire(N:ℕ)(β:ℝ)(l:ℕ):Differentiable ℂ (lengthThermalLayer N β l):=by
  unfold lengthThermalLayer
  fun_prop

theorem actual_thermal_absolute_on_inner{N:ℕ}(hN:0<N)(β η:ℝ)(hη:0<η)(H:η≤β)
    (z:ℂ)(hz:z∈couplingHalfplane N β η):
    Summable (fun l:ℕ=>‖lengthThermalLayer N β l z‖):=
  (actual_length_major_summable N η hη).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun l=>actual_layer_major hN β η H l z hz)

lemma halfplane_inner_cover{N:ℕ}(hN:0<N)(β:ℝ)(hβ:0<β)(z:ℂ)
    (hz:z∈couplingHalfplane N β 0):
    ∃η:ℝ,0<η∧η≤β∧z∈couplingHalfplane N β η:=by
  have P:=lengthEnergyCap_pos hN
  have X:-(β-0)/lengthEnergyCap N<z.re:=hz
  have T:= (div_lt_iff₀ P).mp X
  have Y:0<β+lengthEnergyCap N*z.re:=by nlinarith
  let η:=min β (β+lengthEnergyCap N*z.re)/2
  have E:0<η:=div_pos (lt_min hβ Y) (by norm_num)
  have H:η≤β:=by
    dsimp [η]
    have K:=min_le_left β (β+lengthEnergyCap N*z.re)
    linarith
  refine ⟨η,E,H,?_⟩
  change -(β-η)/lengthEnergyCap N<z.re
  apply (div_lt_iff₀ P).mpr
  have R:=min_le_right β (β+lengthEnergyCap N*z.re)
  dsimp [η]
  nlinarith

theorem actual_length_thermal_absolute{N:ℕ}(hN:0<N)(β:ℝ)(hβ:0<β)(z:ℂ)
    (hz:z∈couplingHalfplane N β 0):
    Summable (fun l:ℕ=>‖lengthThermalLayer N β l z‖):=by
  obtain ⟨η,E,H,W⟩:=halfplane_inner_cover hN β hβ z hz
  exact actual_thermal_absolute_on_inner hN β η E H z W

theorem actual_length_thermal_holomorphic{N:ℕ}(hN:0<N)(β:ℝ)(hβ:0<β):
    DifferentiableOn ℂ (actualLengthThermal N β) (couplingHalfplane N β 0):=by
  intro z hz
  obtain ⟨η,E,H,W⟩:=halfplane_inner_cover hN β hβ z hz
  have K: DifferentiableOn ℂ (actualLengthThermal N β) (couplingHalfplane N β η):=
    Complex.differentiableOn_tsum_of_summable_norm (actual_length_major_summable N η E)
      (fun l=>(thermal_layer_entire N β l).differentiableOn)
      (couplingHalfplane_open N β η)
      (fun l z hz=>actual_layer_major hN β η H l z hz)
  exact ((K z W).differentiableAt ((couplingHalfplane_open N β η).mem_nhds W)).differentiableWithinAt

#print axioms actual_length_thermal_absolute
#print axioms actual_length_thermal_holomorphic
end AdS5CFT4.SUSY.CompactMixed

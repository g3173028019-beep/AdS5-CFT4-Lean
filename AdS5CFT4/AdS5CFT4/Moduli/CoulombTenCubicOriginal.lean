import AdS5CFT4.Moduli.CoulombTenCubic
/-! Bind the mixed three-root color expression to the actual
normalized local Yang–Mills curvature square. Polarize the
coefficient of t³ in its exact field-shift polynomial. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge Matrix LandauW
open scoped BigOperators

theorem bracket_add_left {N:ℕ}(A B C:Colour N Smooth):
    Gauge.bracket (A+B) C=Gauge.bracket A C+Gauge.bracket B C:=by
  unfold Gauge.bracket
  simp only [add_mul,mul_add]
  abel

theorem bracket_add_right {N:ℕ}(A B C:Colour N Smooth):
    Gauge.bracket A (B+C)=Gauge.bracket A B+Gauge.bracket A C:=by
  unfold Gauge.bracket
  simp only [add_mul,mul_add]
  abel

theorem tangent_add {N:ℕ}(x:Positions N)(A B:Bosons N Smooth)(i j:Label):
    tangentTensor continuum (rootVacuum x) (A+B) i j=
      tangentTensor continuum (rootVacuum x) A i j+tangentTensor continuum (rootVacuum x) B i j:=by
  unfold tangentTensor coupled
  simp only [Pi.add_apply,map_add,bracket_add_right]
  abel

def cubicRow {N:ℕ}(x:Positions N)(A:Bosons N Smooth)(i j:Label):Smooth:=
    pair (tangentTensor continuum (rootVacuum x) A i j) (Gauge.bracket (A i) (A j))

theorem any_row_square {R:Type*}[CommRing R]{N:ℕ}(H L Q:Colour N R)(t:R):
    pair (H+t • (L+t • Q)) (H+t • (L+t • Q))=
      pair H H+2*t*pair H L+t^2*(2*pair H Q+pair L L)+2*t^3*pair L Q+t^4*pair Q Q:=by
  simp only [pair_add_left,pair_add_right,pair_smul_left,pair_smul_right]
  rw [pair_symm L H,pair_symm Q H,pair_symm Q L]
  ring

theorem actual_action_row_cubic {N:ℕ}(x:Positions N)(A:Bosons N Smooth)(i j:Label)(t:Smooth)
    (ht:∀μ,continuum.partialD μ t=0):
    let H:=tensor continuum (rootVacuum x) i j
    let L:=tangentTensor continuum (rootVacuum x) A i j
    let Q:=Gauge.bracket (A i) (A j)
    pair (tensor continuum (Gauge.shift (rootVacuum x) A t) i j)
      (tensor continuum (Gauge.shift (rootVacuum x) A t) i j)=
      pair H H+2*t*pair H L+t^2*(2*pair H Q+pair L L)+2*t^3*cubicRow x A i j+t^4*pair Q Q:=by
  dsimp only
  rw [tensor_shift continuum (rootVacuum x) A t ht]
  exact any_row_square _ _ _ _

theorem actual_row_polarization {N:ℕ}(x:Positions N)(A B C:Bosons N Smooth)(i j:Label):
    cubicRow x (A+B+C) i j-cubicRow x (A+B) i j-cubicRow x (B+C) i j-
      cubicRow x (C+A) i j+cubicRow x A i j+cubicRow x B i j+cubicRow x C i j=
      mixedSlot x A B C i j+mixedSlot x B C A i j+mixedSlot x C A B i j:=by
  unfold cubicRow mixedSlot
  simp only [tangent_add,Pi.add_apply,bracket_add_left,bracket_add_right,pair_add_left,pair_add_right]
  abel

def originalCubic {N:ℕ}(x:Positions N)(A:Bosons N Smooth):Smooth:=
    ∑i:Label,∑j:Label,const ((weight10 i*weight10 j:ℝ):ℂ)*cubicRow x A i j

theorem actual_original_mixed_cubic {N:ℕ}(x:Positions N)(A B C:Bosons N Smooth):
    originalCubic x (A+B+C)-originalCubic x (A+B)-originalCubic x (B+C)-
      originalCubic x (C+A)+originalCubic x A+originalCubic x B+originalCubic x C=
      rawThree x A B C:=by
  unfold originalCubic rawThree cyclicTerm
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←mul_add,←mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_row_polarization]

#print axioms actual_action_row_cubic
#print axioms actual_original_mixed_cubic
end AdS5CFT4.Moduli.CoulombLongitudinal

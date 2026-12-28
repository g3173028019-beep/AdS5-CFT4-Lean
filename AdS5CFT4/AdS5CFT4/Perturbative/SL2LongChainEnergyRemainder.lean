import AdS5CFT4.Perturbative.SL2LongChainZeroPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A global fixed-g quartic remainder for the actual two-magnon
radical energy. This separates the finite-length momentum correction
from the higher-order Taylor remainder of the measured dispersion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real MagnonRep BES
set_option backward.isDefEq.respectTransparency false

theorem sin_square_defect(p:ℝ)(P:0≤p):
    0≤(p/2)^2-sin (p/2)^2 ∧ (p/2)^2-sin (p/2)^2≤p^4/48:=by
  have R:|p/2|=p/2:=abs_of_nonneg (by positivity)
  have T:=abs_sin_le_abs (x:=p/2)
  rw [R] at T
  have A:sin (p/2)^2≤(p/2)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) T _
  refine ⟨sub_nonneg.mpr A,?_⟩
  have U:|p/2+sin (p/2)|≤p:=(abs_add_le _ _).trans (by linarith)
  have V:=Real.abs_sub_sin_le (p/2)
  rw [R] at V
  have J:|(p/2)^2-sin (p/2)^2|≤((p/2)^3/6)*p:=by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul V U (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr A)] at J
  linarith

theorem actual_pair_energy_quartic(g p:ℝ)(P:0≤p):
    0≤4*g^2*p^2-(2*energy g p-2) ∧
    4*g^2*p^2-(2*energy g p-2)≤(g^2/3+4*g^4)*p^4:=by
  let x:=16*g^2*sin (p/2)^2
  let E:=energy g p
  have Z:E^2=1+x:=by unfold E x energy;exact sq_sqrt (by positivity)
  have T:1≤E:=energy_ge_one _ _
  have Q:0≤x:=by dsimp [x];positivity
  have A:0≤4*g^2*p^2-x ∧ 4*g^2*p^2-x≤g^2/3*p^4:=by
    have H:=sin_square_defect p P
    have J:=mul_le_mul_of_nonneg_left H.2 (show 0≤16*g^2 by positivity)
    have K:=mul_nonneg (show 0≤16*g^2 by positivity) H.1
    dsimp [x]
    constructor <;>nlinarith
  have B:x-(2*E-2)=(E-1)^2:=by nlinarith [Z]
  have C:E-1≤x/2:=by nlinarith [sq_nonneg (E-1),Z]
  have D:(E-1)^2≤(2*g^2*p^2)^2:=
    pow_le_pow_left₀ (sub_nonneg.mpr T) (by linarith [A.1,C]) 2
  change 0≤4*g^2*p^2-(2*E-2) ∧ _
  constructor <;>nlinarith [A.1,A.2,B,D,sq_nonneg (E-1)]

#print axioms actual_pair_energy_quartic
end AdS5CFT4.Perturbative.BetheFiniteG

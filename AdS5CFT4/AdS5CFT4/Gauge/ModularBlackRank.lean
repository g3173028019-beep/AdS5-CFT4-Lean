import AdS5CFT4.Gauge.ModularBlackConstant
/-! Fixed τ large-rank scaling of this specific local modular
R^4 correction. The exact relative order N^(−3/2) is distinct
from the fixed-'t Hooft-coupling planar expansion, whose
tree and genus-one terms were identified independently. -/
noncomputable section
namespace AdS5CFT4.Gauge.ModularBlack
open Real UpperHalfPlane AdS5CFT4.Localization.IIBR4Lattice
open scoped UpperHalfPlane
theorem exact_relative_rank {N:ℕ}(hN:0<N)(τ:ℍ):
    relativeN N τ*(N:ℝ)*sqrt N=15*E τ/(16*(4*π)*sqrt (4*π)):=by
  have P:0<(N:ℝ):=by positivity
  unfold relativeN colorRadius
  rw [sqrt_mul (by positivity:0≤4*π)]
  field_simp [P.ne',(sqrt_pos.mpr P).ne',pi_ne_zero,(sqrt_pos.mpr (by positivity:0<4*π)).ne'] <;>ring
theorem rank_absolute_coefficient {N:ℕ}(hN:0<N)(τ:ℍ)(T:ℝ):
    (-π^2*(N:ℝ)^2*T^4/8)*relativeN N τ/sqrt N=
      -π^2*T^4/8*(15*E τ/(16*(4*π)*sqrt (4*π))):=by
  have P:0<(N:ℝ):=by positivity
  have A:=exact_relative_rank hN τ
  have H:(N:ℝ)^2/sqrt N=(N:ℝ)*sqrt N:=by
    apply (div_eq_iff (sqrt_pos.mpr P).ne').mpr
    calc
      (N:ℝ)^2=(N:ℝ)*(sqrt N)^2:=by rw [sq_sqrt P.le];ring
      _=_:=by ring
  calc
    _=(-π^2*T^4/8)*((N:ℝ)^2/sqrt N)*relativeN N τ:=by ring
    _=(-π^2*T^4/8)*(relativeN N τ*(N:ℝ)*sqrt N):=by rw [H];ring
    _=_:=by rw [A]
#print axioms exact_relative_rank
#print axioms rank_absolute_coefficient
end AdS5CFT4.Gauge.ModularBlack

import AdS5CFT4.Gauge.RMaxwellDC
import AdS5CFT4.Protected.RCurrentNormalization

/-! # Thermal transport normalization against the independently measured R current
The unit SO(2) rotation gives one complex scalar charge +1 (Tr in 4 of
SU(4) is 1). A generator scaled by 1/√2 has half these two-current
coefficients. This is an iff calibration against the measured *free* C_J,
not a claim that quantum nonrenormalization or ten-dimensional gauging
has been proved. Conductivity is computed using the exact DC field. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent
open Real AdS5CFT4.Moduli.Black
open AdS5CFT4.Protected.Witten.RCurrent (freeCJ kinetic_calibration)

theorem thermal_from_CJ {n:ℕ} (hn:0<n) {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2)
    (cal:(6/π^2)/(g2/L)=freeCJ n):
    chi L H g2=n*(hawkingT L H)^2/4 ∧ sigmaDC L H g2=n*hawkingT L H/(8*π) ∧
    sigmaDC L H g2/chi L H g2=1/(2*π*hawkingT L H) := by
  have en:0<(n:ℝ):=by exact_mod_cast hn
  have g: g2/L=8*π^2/(n:ℝ):=(kinetic_calibration hn (div_pos hg hL)).mp cal
  have C:g2*(n:ℝ)=8*π^2*L:=by field_simp [hL.ne',en.ne'] at g;linear_combination g
  refine ⟨?_,?_,(einstein_relation hL hH hg).1.trans (einstein_relation hL hH hg).2⟩
  · unfold chi hawkingT;field_simp [hL.ne',hg.ne',pi_ne_zero];linear_combination -C
  · unfold sigmaDC hawkingT;field_simp [hL.ne',hg.ne',pi_ne_zero];linear_combination -C

theorem adjoint_input_ratio {N:ℕ} (n:0<N) : ((N^2-1:ℕ):ℝ)=(N:ℝ)^2-1:=by
  have ps:1≤N^2:=Nat.one_le_pow _ _ n
  rw [Nat.cast_sub ps];push_cast;rfl

#print axioms thermal_from_CJ
end AdS5CFT4.Gauge.RCurrent

import AdS5CFT4.Protected.GlobalQuarticContactDictionary
import AdS5CFT4.Protected.BFSourceResponse
import AdS5CFT4.Protected.GaugedMaurerMetric
import AdS5CFT4.Moduli.D3Newton
/-! Selected actual 20′ identical real scalar local quartic in
the established SL(6)/SO(6) exponential coordinate and canonical
unit scalar kinetic convention. The original 5d gauged Lagrangian
and its overall Einstein normalization are the explicit physical
inputs. This is only the indicated local potential contact piece:
its contribution is not the complete 20′ multiplet anomalous
dimension (other cubic exchanges, gravity and field scheme matter). -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic
open AdS5CFT4.Protected.GaugedScalar Matrix Real Filter
open scoped BigOperators Matrix.Norms.Operator Topology

def generator:M:=diagonal ![1,-1,0,0,0,0]

lemma generator_trace:generator.trace=0:=by norm_num [generator,trace_diagonal,Fin.sum_univ_succ]
lemma generator_square:(generator^2).trace=2:=by
 rw [generator,Matrix.diagonal_pow,trace_diagonal]
 norm_num [Fin.sum_univ_succ]
lemma generator_cube:(generator^3).trace=0:=by
 rw [generator,Matrix.diagonal_pow,trace_diagonal]
 norm_num [Fin.sum_univ_succ]
lemma generator_quartic:(generator^4).trace=2:=by
 rw [generator,Matrix.diagonal_pow,trace_diagonal]
 norm_num [Fin.sum_univ_succ]

/-- Literal real scalar restricted jets of the already measured
original exponentiated SL(6) action. The symmetric traceless chosen
direction has canonical quadratic kinetic coefficient −1/2 and
vanishing selected scalar cubic and derivative quartic self vertex. -/
theorem actual_20prime_local:
 coef generator 0= -12∧coef generator 1=0∧coef generator 2= -2∧
 coef generator 3=0∧coef generator 4=1/3∧
 mc generator generator 0=2∧mc generator generator 1=0∧mc generator generator 2=0:=by
 have Q:=potential_jets generator generator_trace
 have P:=metric_jets generator generator
 rw [generator_square,generator_cube,generator_quartic] at Q
 rw [generator_square,show AdS5CFT4.Protected.GaugedScalar.commutator generator generator=0 by unfold AdS5CFT4.Protected.GaugedScalar.commutator;abel] at P
 norm_num at Q P
 exact ⟨Q.1,Q.2.1,Q.2.2.1,Q.2.2.2.1,Q.2.2.2.2,P.1,P.2.1,P.2.2⟩

/-- Exact contribution of this potential coefficient after the
physical 1/(16πG5) overall action and unit kinetic field rescale
φ=√(16πG5)·ϕ. Potential and action radius are restored explicitly. -/
def canonicalLocalG(L G5:ℝ):ℝ:=
 ((4:ℕ).factorial:ℝ)*((sqrt (16*π*G5))^4/(16*π*G5*L^2))*(coef generator 4).re

theorem actual_local_g {L G5:ℝ}(hL:0<L)(hG:0<G5):
 canonicalLocalG L G5=128*π*G5/L^2:=by
 unfold canonicalLocalG
 rw [actual_20prime_local.2.2.2.2.1,
   show (sqrt (16*π*G5))^4=(16*π*G5)^2 by
     rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt (by positivity)]]
 norm_num [Nat.factorial]
 field_simp [hL.ne',hG.ne',Real.pi_ne_zero] <;>ring

theorem physical_local_energy {L G5:ℝ}(hL:0<L)(hG:0<G5):
 energyRead L 2 (canonicalLocalG L G5) 2=8*G5/(3*π*L^3):=by
 rw [(physical_energy_shift hL (by norm_num:2≤(2:ℝ)) _).2.2,actual_local_g hL hG]
 norm_num
 field_simp [hL.ne',Real.pi_ne_zero] <;>ring

/-- Restore the D3 measured flux/Einstein normalization, not a
large-N coefficient fitted from the scalar channel. -/
theorem physical_D3_selected_contact {gs α L G10 G5 r:ℝ}(hg:0<gs)(hα:0<α)
 (hL:0<L)(h10:0<G10)(hG:0<G5)(hr:0<r)(N:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (reduced:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 energyRead L 2 (canonicalLocalG L G5) 2=4/(3*(N:ℝ)^2):=by
 have H:=AdS5CFT4.Moduli.D3_five_newton_factor hg hα hL h10 hG hr N quantized iib reduced
 have K:(N:ℝ)≠0:=by
   intro e;rw [e,zero_pow (by norm_num),zero_div] at H
   exact (div_pos (by positivity : 0<π*L^3) (by positivity :0<8*G5)).ne' H
 have W:π*L^3=2*G5*(N:ℝ)^2:=by
   have E:=(div_eq_iff (by positivity : (8*G5:ℝ)≠0)).mp H
   linear_combination E
 rw [physical_local_energy hL hG]
 apply (div_eq_div_iff (by positivity) (by positivity)).2
 linear_combination -12*W

/-- The independently verified BF logarithmic-source/extrapolate
propagator has precisely the same unit-radius coefficient, with the
canonical five-dimensional L³ factor restored. No singular Δ>2
source division is applied at Δ=2. -/
theorem true_BF_leg {L:ℝ}(hL:0<L)(z q:ℝ):
 normFactor L 2*(z/(z^2+q))^2=AdS5CFT4.Protected.Witten.BF.propagator z q/L^3:=by
 rw [actual_norm_factor hL (by norm_num:2≤(2:ℝ))]
 unfold AdS5CFT4.Protected.Witten.BF.propagator
 norm_num
 rw [div_pow]
 simp only [div_eq_mul_inv,_root_.mul_inv_rev]
 ring

/-- Independent actual plain scalar D-contact log for the very same
physical local potential coefficient, in the given scalar field
scheme. This is not the complete physical four-point amplitude. -/
theorem physical_D3_selected_log {gs α L G10 G5 r:ℝ}(hg:0<gs)(hα:0<α)
 (hL:0<L)(h10:0<G10)(hG:0<G5)(hr:0<r)(N:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (reduced:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 Tendsto (fun U=>canonicalReduced L 2 (canonicalLocalG L G5) U/(U^(2:ℝ)*log U))
  (𝓝[>] (0:ℝ)) (𝓝 (4/(3*(N:ℝ)^2))):=by
 rw [←physical_D3_selected_contact hg hα hL h10 hG hr N quantized iib reduced]
 have T:=actual_contact_energy_dictionary hL (canonicalLocalG L G5) 1 (by norm_num)
 rw [show ((1:ℕ):ℝ)+1=2 by norm_num] at T
 exact T

#print axioms actual_20prime_local
#print axioms actual_local_g
#print axioms physical_D3_selected_contact
#print axioms true_BF_leg
#print axioms physical_D3_selected_log
end AdS5CFT4.Protected.GlobalQuartic

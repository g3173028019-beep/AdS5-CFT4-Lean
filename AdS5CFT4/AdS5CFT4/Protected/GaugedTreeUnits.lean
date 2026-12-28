import AdS5CFT4.Protected.GaugedCubicSource
import AdS5CFT4.Protected.GaugedMaurerMetric
import AdS5CFT4.Protected.MultipletMeasuredExchange
import AdS5CFT4.Moduli.D3Newton
/-! # One Newton coefficient fixes the BF scalar, SO(6) Maxwell and graviton couplings
Here n is the dimension entering the measured stress anomaly and
K=L³/(16πG₅). The independent flux-derived D3 coefficient gives n=N²;
an exact classical derivation of n=N²−1 is not claimed. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar.Coupling
open Real StressWick Witten Witten.BFExchange Witten.RCurrent Witten.Graviton
def newton (L G:ℝ):=L^3/(16*π*G)
def canonical (K:ℝ):=2*K/(sqrt (K/2))^3
/-- +1/4 tr(dX)² implies the 1/2 in the source two-point. -/
def sourceTwo (K:ℝ):=K/2*BF.normC
def sourceFour (K:ℝ):=K*BF.normC^4/(sourceTwo K)^2
theorem scalar_normalization {K:ℝ} (h:0<K):(canonical K)^2=32/K:=by
  unfold canonical;rw [div_pow,←pow_mul,show 3*2=2*3 by decide,pow_mul,sq_sqrt (by linarith)]
  field_simp [h.ne'] <;> ring
theorem four_units {K:ℝ} (h:0<K):sourceFour K=4*BF.normC^2/K:=by
  unfold sourceFour sourceTwo;have Q:BF.normC≠0:=by unfold BF.normC;positivity
  field_simp [Q,h.ne'] <;> ring
lemma newton_pos {L G:ℝ} (h:0<L) (g:0<G):0<newton L G:=by unfold newton;positivity
theorem calibrations {n:ℕ} (hn:0<n) {L G:ℝ} (hL:0<L) (hG:0<G)
    (N:newton L G=n/(8*π^2)):
    (unitCubic (canonical (newton L G)))^2=(measuredOPE n)^2 ∧
    (6/π^2)/(newton L G)⁻¹=freeCJ n ∧ CTkin L G (10*n/π^4) ∧
    sourceFour (newton L G)*(π^2/2)=4/n:=by
  have P:=newton_pos hL hG;have h:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have K:16*π*G/L^3=(newton L G)⁻¹:=by unfold newton;simp [inv_div]
  constructor
  · apply (finite_colour_calibration hn _).2;rw [scalar_normalization P,N]
    field_simp [h,pi_ne_zero] <;> ring
  constructor
  · rw [N];unfold freeCJ;field_simp [pi_ne_zero,h] <;> ring
  constructor
  · unfold CTkin;rw [K,N];field_simp [pi_ne_zero,h] <;> ring
  · rw [four_units P,N];unfold BF.normC;field_simp [pi_ne_zero,h] <;> ring
/-- Actual five-form flux, ten-dimensional Newton convention and the proved
S5 Einstein singlet reduction, not a stress match, determine the leading law. -/
theorem from_D3 {gs α L G10 G r:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
    (hG:0<G) (hr:0<r) (N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    newton L G=(N:ℝ)^2/(8*π^2):=by
  have H:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib red
  calc newton L G=(π*L^3/(8*G))/(2*π^2):=by unfold newton;field_simp [pi_ne_zero,hG.ne'] <;> ring
       _=(N:ℝ)^2/(8*π^2):=by rw [H];ring
end AdS5CFT4.Protected.GaugedScalar.Coupling
#print axioms AdS5CFT4.Protected.GaugedScalar.Coupling.calibrations
#print axioms AdS5CFT4.Protected.GaugedScalar.Coupling.from_D3

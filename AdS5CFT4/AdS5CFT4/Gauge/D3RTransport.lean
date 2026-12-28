import AdS5CFT4.Gauge.RMaxwellDC
import AdS5CFT4.Gauge.ROpticalPhysicalSum
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! # Independent ten-dimensional absolute R-charge transport
A geometric S⁵ angle gauges a scalar of charge +1; the S⁵-average of
the mixed metric/four-form massless mode fixes its kinetic term.
No fitting to C_J, χ or the conductivity is used. Tree-level N²,
not the exact finite-SU(N) coefficient N²−1. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent.D3
open AdS5CFT4.Moduli.Black AdS5CFT4.Protected.KK.RVector Real Set MeasureTheory
def gSquared (L G:ℝ):=L/inverseCoupling L G
theorem physical_coefficients {gs α L G10 G R H:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
 (hG:0<G) (hr:0<R) (hH:0<H) {N:ℕ} (hn:0<N)
 (flux:Moduli.magneticFiveFlux gs 1 (L^4) R=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:Moduli.EHZeroModeMatches L G10 G):
  0<gSquared L G ∧ chi L H (gSquared L G)=(N:ℝ)^2*(hawkingT L H)^2/4 ∧
  sigmaDC L H (gSquared L G)=(N:ℝ)^2*hawkingT L H/(8*π) ∧
  sigmaDC L H (gSquared L G)/chi L H (gSquared L G)=1/(2*π*hawkingT L H) ∧
  (6/π^2)/(gSquared L G/L)=3*(N:ℝ)^2/(4*π^4):=by
  have raw:=physical_source hg ha hl ht hG hr N flux iib red
  have nr:0<(N:ℝ):=by exact_mod_cast hn
  have p : 0 < inverseCoupling L G:=by rw [raw.1];positivity
  have c:0<gSquared L G:=div_pos hl p
  have ca:(6/π^2)/(gSquared L G/L)=3*(N:ℝ)^2/(4*π^4):=by
    rw [←raw.2];unfold gSquared;field_simp [hl.ne',p.ne',pi_ne_zero]
  have e:gSquared L G*(N:ℝ)^2=8*π^2*L:=by
    unfold gSquared;rw [raw.1];field_simp [nr.ne',pi_ne_zero]
  refine ⟨c,?_,?_,(einstein_relation hl hH c).1.trans (einstein_relation hl hH c).2,ca⟩
  · unfold chi hawkingT;field_simp [hl.ne',c.ne',pi_ne_zero];linear_combination -e
  · unfold sigmaDC hawkingT;field_simp [hl.ne',c.ne',pi_ne_zero];linear_combination -e
theorem true_currents {gs α L G10 G R H:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
 (hG:0<G) (hr:0<R) (hH:0<H) {N:ℕ} (hn:0<N)
 (flux:Moduli.magneticFiveFlux gs 1 (L^4) R=(2*π)^4*α^2*N) (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (red:Moduli.EHZeroModeMatches L G10 G) (μ E:ℝ) {r:ℝ} (Hle:H≤r):
  -density L (gSquared L G) r (lapse L H r) ((deriv (potential μ H) r:ℝ):ℂ) 0 0 .r .v
     =((((N:ℝ)^2*(hawkingT L H)^2/4)*μ:ℝ):ℂ) ∧
  -density L (gSquared L G) r (lapse L H r) 0 ((deriv (dcField L H E) r:ℝ):ℂ) (-E) .r (.x 0)
     =((((N:ℝ)^2*hawkingT L H/(8*π))*E:ℝ):ℂ):=by
  have c:=physical_coefficients hg ha hl ht hG hr hH hn flux iib red
  constructor
  · rw [(static_charge hl hH μ (gSquared L G)).2.2 r Hle,c.2.1]
  · rw [(global_dc hl hH E (gSquared L G)).2 r Hle,c.2.2.1]
theorem absolute_optical_sum {gs α L G10 G R H:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
 (hG:0<G) (hr:0<R) (hH:0<H) {N:ℕ} (hn:0<N)
 (flux:Moduli.magneticFiveFlux gs 1 (L^4) R=(2*π)^4*α^2*N) (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (red:Moduli.EHZeroModeMatches L G10 G):
  let X:=fun Ω:ℝ=>ROptics.Source.opticalConductivity L H (gSquared L G) (Ω*L^2/(2*H))-(N:ℝ)^2/(16*π)*Ω
  IntegrableOn X (Ioi 0) ∧ (∫Ω in Ioi (0:ℝ),X Ω)=0:=by
  have c:=physical_coefficients hg ha hl ht hG hr hH hn flux iib red
  have a:=ROptics.Source.optical_sum_rule hl hH c.1
  have v:π^3/12*((6/π^2)/(gSquared L G/L))=(N:ℝ)^2/(16*π):=by rw [c.2.2.2.2];field_simp [pi_ne_zero];ring
  have ef : ROptics.Source.thermalExcess L H (gSquared L G) = (fun Ω : ℝ => ROptics.Source.opticalConductivity L H (gSquared L G) (Ω*L^2/(2*H))-(N:ℝ)^2/(16*π)*Ω) := by
    funext Ω;unfold ROptics.Source.thermalExcess;rw [v]
  rw [ef] at a;exact a
#print axioms physical_coefficients
#print axioms true_currents
#print axioms absolute_optical_sum
end AdS5CFT4.Gauge.RCurrent.D3

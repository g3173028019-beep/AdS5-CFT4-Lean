import AdS5CFT4.Protected.ChiralCubicGamma
import AdS5CFT4.Moduli.D3Newton
/-! # Normalized LMRS half-BPS tree OPE coefficient for every nonextremal triple
G/3 in the ordered KK action gives the labelled cubic vertex 2G. The
five-sphere volume was not divided out in the kinetic and cubic coefficients.
The standard D3 normalization therefore gives P=N²/(8π⁵). This computation
uses the specified two-derivative KK action and does not claim nonlinear
IIB reduction or interacting CFT nonrenormalization for every charge. -/
noncomputable section
namespace AdS5CFT4.Protected.ChiralKK
open Real MeasureTheory Witten Witten.Contact RoundFive
def prefactor (N:ℕ):ℝ:=(N:ℝ)^2/(8*π^5)
def twoStrength (N k:ℕ):ℝ:=prefactor N*quadratic k*response k
def threeStrength (N:ℕ) (d:Charges):ℝ:=2*prefactor N*cubicVertex d*sphereTriple d.p d.q d.r*
 contactCoefficient d.data*sourceProduct d
def legFactor (k:ℕ):ℝ:=(k:ℝ)*source k/(k+1)
theorem two_reduced (N:ℕ) {k:ℕ} (hk:2≤k):
 twoStrength N k=16*(N:ℝ)^2*(k:ℝ)*(source k)^2/((2:ℝ)^k*((k:ℝ)+1)^2):=by
 have hn:0<(k:ℝ)-1:=by
   have h:(2:ℝ)≤k:=by exact_mod_cast hk
   linarith
 unfold twoStrength prefactor quadratic sphereTwo
 rw [leg_response hk]
 field_simp [pi_ne_zero,hn.ne'] <;> ring
theorem three_reduced (N:ℕ) (d:Charges):threeStrength N d=
 64*(N:ℝ)^2*(legFactor d.k₁*legFactor d.k₂*legFactor d.k₃)/(2:ℝ)^d.m:=by
 unfold threeStrength
 rw [show 2*prefactor N*cubicVertex d*sphereTriple d.p d.q d.r*contactCoefficient d.data=
  2*prefactor N*(cubicVertex d*sphereTriple d.p d.q d.r*contactCoefficient d.data) by ring,
     contracted_vertex]
 unfold prefactor ratios sites sourceProduct legFactor
 field_simp [pi_ne_zero] <;> ring
theorem two_pos {N k:ℕ} (hN:0<N) (hk:2≤k):0<twoStrength N k:=by
 rw [two_reduced N hk]
 have hs:=positive_source hk
 have hp:0<k:=by omega
 positivity
theorem three_pos {N:ℕ} (hN:0<N) (d:Charges):0<threeStrength N d:=by
 rw [three_reduced]
 have h (k:ℕ) (hk:2≤k):0<legFactor k:=by
   unfold legFactor;have hs:=positive_source hk;have hp:0<k:=by omega
   positivity
 have:=h _ d.degrees.1;have:=h _ d.degrees.2.1;have:=h _ d.degrees.2.2.1
 positivity
theorem ratio_sq (N:ℕ) (d:Charges):
 (N:ℝ)^2*(threeStrength N d)^2=sites d*(twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃):=by
 have pw:(2:ℝ)^d.k₁*(2:ℝ)^d.k₂*(2:ℝ)^d.k₃=((2:ℝ)^d.m)^2:=by
   rw [←pow_add,←pow_add,d.double_m,show 2*d.m=d.m*2 by omega,pow_mul]
 rw [three_reduced,two_reduced N d.degrees.1,two_reduced N d.degrees.2.1,two_reduced N d.degrees.2.2.1]
 unfold sites legFactor
 field_simp
 linear_combination (4096:ℝ)*(N:ℝ)^6*(d.k₁:ℝ)^2*(d.k₂:ℝ)^2*(d.k₃:ℝ)^2*
    (source d.k₁)^2*(source d.k₂)^2*(source d.k₃)^2*pw
/-- Unit two-point normalization with the dimensionless tensor structure stripped. -/
theorem unit_three {N:ℕ} (hN:0<N) (d:Charges):
 threeStrength N d/sqrt (twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃)=
 sqrt (sites d)/N:=by
 let B:=twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃
 have hb:0<B:=mul_pos (mul_pos (two_pos hN d.degrees.1) (two_pos hN d.degrees.2.1)) (two_pos hN d.degrees.2.2.1)
 have hn:0<(N:ℝ):=by exact_mod_cast hN
 have hs:0≤sites d:=by unfold sites;positivity
 have h:=ratio_sq N d
 change (N:ℝ)^2*(threeStrength N d)^2=sites d*B at h
 change threeStrength N d/sqrt B=sqrt (sites d)/N
 apply (div_eq_div_iff (sqrt_pos.mpr hb).ne' hn.ne').mpr
 have sq:(threeStrength N d*N)^2=(sqrt (sites d)*sqrt B)^2:=by
   rw [mul_pow,mul_pow,sq_sqrt hs,sq_sqrt hb.le];nlinarith only [h]
 have hp:=three_pos hN d
 exact (sq_eq_sq₀ (by positivity) (by positivity)).mp sq
/-- No three-point data are used to set Newton's constant: use quantized
magnetic D3 flux and dimensional reduction of the Einstein term. -/
theorem from_D3 {gs α L G10 G r:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
 (hG:0<G) (hr:0<r) (N:ℕ)
 (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
 L^3/(16*π*G)/π^3=prefactor N:=by
 have h:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib red
 unfold prefactor
 field_simp [pi_ne_zero,hG.ne'] at h ⊢
 nlinarith only [h]
end AdS5CFT4.Protected.ChiralKK
#print axioms AdS5CFT4.Protected.ChiralKK.unit_three
#print axioms AdS5CFT4.Protected.ChiralKK.from_D3

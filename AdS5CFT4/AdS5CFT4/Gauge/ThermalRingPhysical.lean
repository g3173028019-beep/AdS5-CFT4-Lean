import AdS5CFT4.Gauge.ThermalRingIntegral
import AdS5CFT4.Gauge.HTLPhysical
/-! Leading nonanalytic soft thermal free energy of 4d N=4 SYM. The external
physical input is dimensional reduction/one-loop Gaussian determinant of the
static A0 and six scalar adjoint fields (Andersen--Du--Strickland--Tantary,
arXiv:2111.12160 Eq.(5),(51) before the displayed integral evaluation), and
scalar thermal self-energy (Czajka--Mrówczyński arXiv:1203.1856 Eq.(65)).
The independently proven HTL thermal measure and electric screening give
both positive masses. The actual convergent 3d ring integral has already
been checked with real cutoffs, not inserted from Eq.(51). No hard two-loop
coefficient, higher ring loops, or all-coupling interpolation asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalRing
open Real Set MeasureTheory AdS5CFT4.Gauge.HTL

def adjDim(N:ℕ):ℝ:=(N:ℝ)^2-1
def lambda(g:ℝ)(N:ℕ):ℝ:=g^2*(N:ℝ)
def mS(T ℓ:ℝ):ℝ:=T*sqrt ℓ
def mE(T ℓ:ℝ):ℝ:=T*sqrt (2*ℓ)
def softRing(T ℓ:ℝ)(N:ℕ):ℝ:=
    -(adjDim N*T/2)*(4*π/(2*π)^3)*(∫p in Ioi (0:ℝ),rad (mE T ℓ) p+6*rad (mS T ℓ) p)

def freeF(T:ℝ)(N:ℕ):ℝ:= -AdS5CFT4.Moduli.Black.Gas.freeEnergyDensity (adjDim N) T/3

theorem thermal_scalar_mass {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ):
    (mS T (lambda g N))^2=coeff g T N:=by
  unfold mS lambda coeff
  rw [hard_measure Tp,mul_pow,Real.sq_sqrt (by positivity)];ring

theorem thermal_electric_mass {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ):
    (mE T (lambda g N))^2=2*coeff g T N:=by
  unfold mE lambda coeff
  rw [hard_measure Tp,mul_pow,Real.sq_sqrt (by positivity)];ring

theorem original_ring_determinant {T ℓ:ℝ}(Tp:0<T)(Lp:0<ℓ)(N:ℕ):
    softRing T ℓ N= -(adjDim N*T)/(12*π)*((mE T ℓ)^3+6*(mS T ℓ)^3):=by
  obtain ⟨I,A⟩:=actual_radial_integral (m:=mE T ℓ) (by unfold mE;positivity)
  obtain ⟨J,B⟩:=actual_radial_integral (m:=mS T ℓ) (by unfold mS;positivity)
  unfold softRing
  rw [integral_add I (J.const_mul 6),integral_const_mul,A,B]
  field_simp [Real.pi_ne_zero];ring

theorem actual_nonanalytic {T ℓ:ℝ}(Tp:0<T)(Lp:0<ℓ)(N:ℕ):
    softRing T ℓ N= -(adjDim N*(3+sqrt 2)*T^4)/(6*π)*(sqrt ℓ)^3:=by
  rw [original_ring_determinant Tp Lp N]
  unfold mE mS
  rw [Real.sqrt_mul (by norm_num :0≤(2:ℝ))]
  have H:(sqrt (2:ℝ))^2=2:=Real.sq_sqrt (by norm_num)
  have E:sqrt (2:ℝ)^3=2*sqrt 2:=by rw [pow_succ,H]
  rw [mul_pow,show (sqrt (2:ℝ)*sqrt ℓ)^3=(sqrt 2)^3*(sqrt ℓ)^3 by rw [mul_pow],E]
  field_simp [Real.pi_ne_zero];ring

theorem actual_ideal {T:ℝ}(Tp:0<T)(N:ℕ):freeF T N= -π^2*adjDim N*T^4/6:=by
  rw [freeF,AdS5CFT4.Moduli.Black.Gas.free_density Tp];ring

theorem normalized_ring {T ℓ:ℝ}(Tp:0<T)(Lp:0<ℓ){N:ℕ}(Np:1<N):
    softRing T ℓ N/freeF T N=(3+sqrt 2)/π^3*(sqrt ℓ)^3:=by
  rw [actual_nonanalytic Tp Lp N,actual_ideal Tp N]
  have C:0<adjDim N:=by
    unfold adjDim
    have A:(1:ℝ)<N:=by exact_mod_cast Np
    nlinarith [sq_nonneg ((N:ℝ)-1)]
  field_simp [C.ne',Tp.ne',Real.pi_ne_zero] <;>ring
#print axioms thermal_scalar_mass
#print axioms original_ring_determinant
#print axioms actual_nonanalytic
#print axioms normalized_ring
end AdS5CFT4.Gauge.ThermalRing

import AdS5CFT4.Localization.CircleMTheoryRadius
import AdS5CFT4.Moduli.D3Flux
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! # Actual unsmeared sphere flux coefficients
D2 and M2 use independently supplied supergravity magnetic dual
flux normalizations, respectively -(*7 dH)/g_s' and -(*8 dH).
Their quantized units are (2π)^5 α'^(5/2) and (2π l_p)^6.
The genuine angular measures, radial derivatives and radial area
powers give the coefficients of the unsmeared harmonic profiles.
The M2 result agrees with the k=1 old 4/3 Freund–Rubin radius
relation; this is the ordinary transverse circle, not the Hopf
orbifold circle. D3 coefficient is already measured in Moduli.
-/
noncomputable section
open Real MeasureTheory Matrix Metric Set
namespace AdS5CFT4.Localization.CircleImageFlux

abbrev Transverse(d:ℕ):=EuclideanSpace ℝ (Fin d)
abbrev Sphere(d:ℕ):=Metric.sphere (0:Transverse d) 1
def angular(d:ℕ) [NeZero d]:Measure (Sphere d):=(volume:Measure (Transverse d)).toSphere
theorem S6_area:(angular 7).real univ=16*Real.pi^3/15:=by
  unfold angular
  rw [Measure.toSphere_real_apply_univ,measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (k:=3) (show Module.finrank ℝ (Transverse 7)=2*3+1 by simp [Transverse])]
  norm_num [Transverse,Nat.doubleFactorial,ENNReal.toReal_ofReal (by positivity:0≤Real.pi^3*16/105)]
  <;> ring
theorem S7_area:(angular 8).real univ=Real.pi^4/3:=by
  unfold angular
  rw [Measure.toSphere_real_apply_univ,measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k:=4) (show Module.finrank ℝ (Transverse 8)=2*4 by simp [Transverse])]
  norm_num [Transverse,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤Real.pi^4/24)]
  <;> ring

def radial(m:ℕ)(C r:ℝ):ℝ:=C/r^m
theorem actual_radial_derivative(m:ℕ)(C:ℝ){r:ℝ}(R:0<r):
    HasDerivAt (radial m C) (-(m:ℝ)*C/r^(m+1)) r:=by
  have H:=(hasDerivAt_const r C).div ((hasDerivAt_id' r).pow m) (pow_ne_zero _ R.ne')
  unfold radial
  convert H using 1
  cases m with
  | zero => norm_num
  | succ n =>
    simp [Nat.cast_succ,pow_succ]
    field_simp [R.ne']
    <;>ring

/-- Radial angular tangent dilation from its actual positive
Gram determinant. -/
def gram{d k:ℕ}(v:Fin k→Transverse d):Matrix (Fin k) (Fin k) ℝ:=fun i j↦
  ∑a:Fin d,(v i) a*(v j) a
theorem area_dilation{d k:ℕ}(v:Fin k→Transverse d)(V:gram v=1){r:ℝ}(R:0<r):
    Real.sqrt (gram (fun i↦r•v i)).det=r^k:=by
  have E:gram (fun i↦r•v i)=(r^2) • gram v:=by
    ext i j
    simp [gram,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro a _;ring
  rw [E,V,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
  rw [show (r^2)^k=(r^k)^2 by ring,Real.sqrt_sq (by positivity)]

def fluxD2(gs C r:ℝ):ℝ:=
  ∫_ω:Sphere 7,(-r^6/gs)*deriv (radial 5 C) r ∂angular 7
def fluxM2(C r:ℝ):ℝ:=
  ∫_ω:Sphere 8,-r^7*deriv (radial 6 C) r ∂angular 8
theorem measuredD2(gs C:ℝ){r:ℝ}(R:0<r):
    fluxD2 gs C r=16*Real.pi^3*C/(3*gs):=by
  unfold fluxD2
  rw [(actual_radial_derivative 5 C R).deriv,integral_const,smul_eq_mul,S6_area]
  by_cases G:gs=0
  · simp [G]
  · field_simp [G,R.ne'];ring
theorem measuredM2(C:ℝ){r:ℝ}(R:0<r):
    fluxM2 C r=2*Real.pi^4*C:=by
  unfold fluxM2
  rw [(actual_radial_derivative 6 C R).deriv,integral_const,smul_eq_mul,S7_area]
  field_simp [R.ne'];ring

def CD2(gs α:ℝ)(N:ℕ):ℝ:=6*Real.pi^2*gs*N*α^2*Real.sqrt α
def CM2(ell:ℝ)(N:ℕ):ℝ:=32*Real.pi^2*N*ell^6
def CD3(gs α:ℝ)(N:ℕ):ℝ:=4*Real.pi*gs*N*α^2
theorem quantizedD2{gs α r:ℝ}(G:0<gs)(R:0<r)(C:ℝ)(N:ℕ):
    fluxD2 gs C r=(2*Real.pi)^5*α^2*Real.sqrt α*N↔C=CD2 gs α N:=by
  rw [measuredD2 gs C R]
  have Z:16*Real.pi^3/(3*gs)≠0:=by positivity
  have E:(2*Real.pi)^5*α^2*Real.sqrt α*N=16*Real.pi^3/(3*gs)*CD2 gs α N:=by
    unfold CD2
    field_simp [G.ne'];ring
  rw [E,show 16*Real.pi^3*C/(3*gs)=16*Real.pi^3/(3*gs)*C by ring,mul_right_inj' Z]
theorem quantizedM2(ell C:ℝ){r:ℝ}(R:0<r)(N:ℕ):
    fluxM2 C r=(2*Real.pi*ell)^6*N↔C=CM2 ell N:=by
  rw [measuredM2 C R]
  have Z:2*Real.pi^4≠0:=by positivity
  have E:(2*Real.pi*ell)^6*N=2*Real.pi^4*CM2 ell N:=by unfold CM2;ring
  rw [E,mul_right_inj' Z]
theorem quantizedD3{gs α r:ℝ}(G:0<gs)(R:0<r)(h C:ℝ)(N:ℕ):
    Moduli.magneticFiveFlux gs h C r=(2*Real.pi)^4*α^2*N↔C=CD3 gs α N:=
  Moduli.quantized_flux_iff_charge G R h C N

#print axioms S6_area
#print axioms S7_area
#print axioms measuredD2
#print axioms measuredM2
#print axioms quantizedD2
#print axioms quantizedM2
end AdS5CFT4.Localization.CircleImageFlux

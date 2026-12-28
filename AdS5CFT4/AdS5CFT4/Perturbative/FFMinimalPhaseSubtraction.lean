import AdS5CFT4.Perturbative.FFMinimalCutKinematics
import AdS5CFT4.SUSY.CollinearPhaseCut
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Use the independently measured timelike shell phase
volume, not an unconstrained angle integral. The normalized
remaining polar angle has density 2 sinθ cosθ (x=sin²θ),
θ∈[0,π/2]. Universal one-mass triangle subtraction is
performed pointwise before integration; the two crossed
fermion outputs have a vanishing physical azimuth moment. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MinimalFF
open Complex Real MeasureTheory
open AdS5CFT4.Perturbative.Narain (angleResidue measured_residue)
open AdS5CFT4.SUSY.CollinearCut (phaseX shell_phase)
open AdS5CFT4.Perturbative.HarmonicCut.MHV (bracket)
open scoped ComplexConjugate

def polarWeight(θ:ℝ):ℝ:=2*Real.sin θ*Real.cos θ

theorem polar_normalized:(∫θ in (0:ℝ)..Real.pi/2,polarWeight θ)=1:=by
  have D(θ:ℝ):HasDerivAt (fun x:ℝ=>Real.sin x^2) (polarWeight θ) θ:=by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1
    unfold polarWeight;norm_num
  unfold polarWeight at *
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>D θ)
    (by apply Continuous.intervalIntegrable;fun_prop)]
  simp

theorem physical_shell_weight(M ε:ℝ)(he:0<ε)(hM:ε<M):
    (∫θ in (0:ℝ)..Real.pi/2,phaseX M ε*polarWeight θ)=1/(8*Real.pi):=by
  rw [intervalIntegral.integral_const_mul,polar_normalized,mul_one,shell_phase he hM]

def directReduced(r θ φ:ℝ):ℂ:=directFlavor r θ φ-sameFlavor r θ φ

theorem direct_cut_integral(r φ:ℝ)(hr:r≠0):
    (∫θ in (0:ℝ)..Real.pi/2,(polarWeight θ:ℂ)*directReduced r θ φ)= -1:=by
  have E(θ:ℝ):(polarWeight θ:ℂ)*directReduced r θ φ= -(polarWeight θ:ℂ):=by
    by_cases h:Real.sin θ=0
    · simp [polarWeight,h]
    · rw [directReduced,actual_direct_subtraction r θ φ hr h]
      ring
  simp_rw [E,intervalIntegral.integral_neg,intervalIntegral.integral_ofReal,polar_normalized]
  norm_num

/-- The exchange component of the measured scalar tree cut
is exactly one; no universal triangle term accompanies it. -/
theorem swap_cut_integral(M ε:ℝ)(he:0<ε)(hM:ε<M):
    (∫θ in (0:ℝ)..Real.pi/2,phaseX M ε*polarWeight θ)/
      (1/(8*Real.pi))=1:=by
  rw [physical_shell_weight M ε he hM]
  field_simp [Real.pi_ne_zero]

theorem azimuth_phase_zero(k:ℤ)(hk:k≠0):
    (∫φ in (0:ℝ)..2*Real.pi,phase ((k:ℝ)*φ))=0:=by
  have E(φ:ℝ):phase ((k:ℝ)*φ)=cexp (I*(k:ℂ)*(φ:ℂ)):=by
    unfold phase
    push_cast
    congr 1;ring
  simp_rw [E]
  have A:=measured_residue k
  rw [if_neg hk,angleResidue] at A
  exact (div_eq_zero_iff.mp A).resolve_right (by exact_mod_cast (mul_ne_zero (by norm_num: (2:ℝ)≠0) Real.pi_ne_zero))

def fermFirst(r θ φ:ℝ):ℂ:=
  bracket (p1 r) (l2 r θ φ)/bracket (p2 r) (l2 r θ φ)
def fermSecond(r θ φ:ℝ):ℂ:=
  bracket (p2 r) (l1 r θ φ)/bracket (p1 r) (l1 r θ φ)

theorem actual_fermion_weighted(r θ φ:ℝ)(hr:r≠0)(h:Real.sin θ≠0):
    (polarWeight θ:ℂ)*fermFirst r θ φ=
      (2:ℂ)*(Real.cos θ:ℂ)^2*phase φ ∧
    (polarWeight θ:ℂ)*fermSecond r θ φ=
      -(2:ℂ)*(Real.cos θ:ℂ)^2*phase (-φ):=by
  rw [fermFirst,fermSecond,(actual_fermionic_ratios r θ φ hr h).1,
    (actual_fermionic_ratios r θ φ hr h).2,phase_conj]
  unfold polarWeight
  push_cast
  have N:Complex.sin (θ:ℂ)≠0:=by rw [←Complex.ofReal_sin];exact_mod_cast h
  constructor <;>field_simp [N] <;>ring

theorem azimuth_fermions_vanish(r θ:ℝ)(hr:r≠0):
    (∫φ in (0:ℝ)..2*Real.pi,(polarWeight θ:ℂ)*fermFirst r θ φ)=0 ∧
    (∫φ in (0:ℝ)..2*Real.pi,(polarWeight θ:ℂ)*fermSecond r θ φ)=0:=by
  by_cases h:Real.sin θ=0
  · simp [polarWeight,h]
  · simp_rw [(actual_fermion_weighted r θ _ hr h).1,(actual_fermion_weighted r θ _ hr h).2,
      intervalIntegral.integral_const_mul]
    have A:=azimuth_phase_zero 1 (by decide)
    have B:=azimuth_phase_zero (-1) (by decide)
    have B':(∫φ in (0:ℝ)..2*Real.pi,phase (-φ))=0:=by simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using B
    have A':(∫φ in (0:ℝ)..2*Real.pi,phase φ)=0:=by simpa only [Int.cast_one,one_mul] using A
    rw [A',B']
    simp

#print axioms physical_shell_weight
#print axioms direct_cut_integral
#print axioms azimuth_fermions_vanish
end AdS5CFT4.Perturbative.MinimalFF

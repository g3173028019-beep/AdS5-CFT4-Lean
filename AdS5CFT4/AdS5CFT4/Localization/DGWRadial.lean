import AdS5CFT4.Localization.InstantonDictionary
import AdS5CFT4.Localization.InstantonRadial
import AdS5CFT4.Localization.InstantonExact
/-! # First mode of the proposed modular SU(2) integrated correlator
This file is entirely on the independent original one-box Nekrasov
side. Scale the true biased eigenvalue-difference distribution; there
is no Poisson/lattice formula in the definition of the amplitude. -/
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
namespace AdS5CFT4.Localization.DGWRadial
open InstantonResidue InstantonMode InstantonDictionary InstantonRadial

def D (r : ℝ) := r^2+4
def e (y r : ℝ) := exp (-y*r^2)
def L (y r : ℝ) := -8*y^2*r^4/(D r)^2-16*y*r^4/(D r)^3
def rational (r : ℝ) := 6*(3*r^2-4)/(D r)^3
def Q (y r : ℝ) := (4*y*r^3+6*r)/(D r)^2
def pref (y : ℝ) := sqrt y/sqrt π
theorem dpos (r : ℝ) : 0<D r := by unfold D;positivity
theorem scaled {y : ℝ} (hy : 0<y) :
    A y=pref y*∫r : ℝ,e y r*L y r := by
  let F (z : ℝ) := gaussianPDFReal 0 2 z*(z^2*spectral (1/y) (z^2/16))
  have R := radial (fun z ↦spectral (1/y) (z^2/16)) (by unfold spectral;fun_prop)
  have E : A y=(∫z : ℝ,F z)/2 := by
    rw [measured hy];change avg (fun x ↦spectral (1/y) ((gap x)^2/16))=_
    rw [R,integral_gaussianReal_eq_integral_smul (show (2:ℝ≥0)≠0 by norm_num)];rfl
  let s := 2*sqrt y
  have hs : 0<s := by dsimp [s];positivity
  have S : s^2=4*y := by dsimp [s];rw [mul_pow,sq_sqrt hy.le];ring
  have P : sqrt (2*π*2)=2*sqrt π := by rw [show 2*π*2=4*π by ring,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
  have II := Measure.integral_comp_mul_left F s
  have T (r : ℝ) : F (s*r)=(sqrt π)⁻¹*(e y r*L y r) := by
    unfold F;rw [gaussianPDFReal];simp only [NNReal.coe_ofNat,sub_zero,P,mul_pow,S]
    unfold e L spectral D
    rw [show -(4*y*r^2)/(2*2)= -y*r^2 by ring]
    have hr : 0<r^2+4 := dpos r
    have hr' : 1+1/y*(4*y*r^2/16)=(r^2+4)/4 := by field_simp [hy.ne'];ring
    rw [hr'];field_simp [hr.ne',(sqrt_pos.2 pi_pos).ne',hy.ne'] <;>ring
  simp_rw [T] at II;rw [integral_const_mul,abs_of_pos (inv_pos.mpr hs),smul_eq_mul] at II
  rw [E];unfold pref;field_simp [hs.ne',(sqrt_pos.2 pi_pos).ne'] at II ⊢
  dsimp [s] at II
  linear_combination -II

#print axioms scaled
end AdS5CFT4.Localization.DGWRadial

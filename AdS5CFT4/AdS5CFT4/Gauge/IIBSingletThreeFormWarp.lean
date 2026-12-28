import AdS5CFT4.Gauge.IIBSingletThreeFormStress
import AdS5CFT4.Gauge.IIBProductRicci
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Actual metric inverse/volume contraction for the singlet volume
scalar U with external H₃,F₃. Einstein frame ansatz
g10=e^(−10U/3)g5 ⊕ e^(2U)s5 (s5 includes L²).
The original kinetic density −(e^(−φ)H²+e^φ F²)/12 reduces
with coefficient exp(20U/3), so the U field is indeed sourced
by the external three-forms; no scalar force is put in by hand. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBProduct (I J M MM block block_det volume)

theorem inverse_scaled {ι:Type*}[Fintype ι][DecidableEq ι]
    (G:Matrix ι ι ℝ)(hn:G.det≠0){a:ℝ}(an:a≠0):
    (a•G)⁻¹=a⁻¹•G⁻¹:=by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ an,one_smul]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)

theorem twoRaise_scaled {ι:Type*}[Fintype ι][DecidableEq ι]
    (G:Matrix ι ι ℝ)(hn:G.det≠0){a:ℝ}(an:a≠0)(H:Form3 ι)(i j k:ι):
    twoRaise (a•G) H i j k=a⁻¹^2*twoRaise G H i j k:=by
  unfold twoRaise
  rw [inverse_scaled G hn an]
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  ring

theorem contraction_scaled {ι:Type*}[Fintype ι][DecidableEq ι]
    (G:Matrix ι ι ℝ)(hn:G.det≠0){a:ℝ}(an:a≠0)(H F:Form3 ι)(i j:ι):
    contraction (a•G) H F i j=a⁻¹^2*contraction G H F i j:=by
  unfold contraction
  simp_rw [twoRaise_scaled G hn an]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  ring

theorem full_norm_scaled {ι:Type*}[Fintype ι][DecidableEq ι]
    (G:Matrix ι ι ℝ)(hn:G.det≠0){a:ℝ}(an:a≠0)(H F:Form3 ι):
    fullNorm (a•G) H F=a⁻¹^3*fullNorm G H F:=by
  unfold fullNorm
  rw [inverse_scaled G hn an]
  simp_rw [contraction_scaled G hn an]
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  ring

theorem weighted_norm_scaled {g:M}(hn:g.det≠0){a:ℝ}(an:a≠0)(φ:ℝ)(H F:Form3 I):
    weightedNorm (a•g) φ H F=a⁻¹^3*weightedNorm g φ H F:=by
  unfold weightedNorm
  simp_rw [full_norm_scaled g hn an]
  ring

def extScale(U:ℝ):ℝ:=exp (-10*U/3)
def intScale(U:ℝ):ℝ:=exp (2*U)
def warpProduct(g s:M)(U:ℝ):MM:=block (extScale U•g) (intScale U•s)

theorem warp_det_regular {g s:M}(hg:g.det≠0)(hs:s.det≠0)(U:ℝ):
    (extScale U•g).det≠0 ∧ (intScale U•s).det≠0:=by
  simp [Matrix.det_smul,hg,hs,extScale,intScale,(exp_pos _).ne']

theorem actual_warp_full_norm {g s:M}(hg:g.det≠0)(hs:s.det≠0)(U φ:ℝ)(H F:Form3 I):
    weightedNorm (warpProduct g s U) φ (lift3 H) (lift3 F)=exp (10*U)*weightedNorm g φ H F:=by
  obtain ⟨A,B⟩:=warp_det_regular hg hs U
  unfold warpProduct
  rw [actual_weighted_norm A B,weighted_norm_scaled hg (show extScale U≠0 from (exp_pos _).ne')]
  unfold extScale
  rw [←exp_neg,←exp_nat_mul]
  congr 1
  congr 1
  ring

def gramVolume {ι:Type*}[Fintype ι][DecidableEq ι](g:Matrix ι ι ℝ):ℝ:=sqrt |g.det|

theorem actual_warp_det(g s:M)(U:ℝ):
    (warpProduct g s U).det=exp (-20*U/3)*g.det*s.det:=by
  unfold warpProduct extScale intScale
  rw [block_det,Matrix.det_smul,Matrix.det_smul]
  norm_num
  rw [←exp_nat_mul,←exp_nat_mul]
  calc _=exp (5*(-10*U/3))*exp (5*(2*U))*g.det*s.det:=by ring
       _=_:=by rw [←exp_add];congr 2;ring

theorem actual_warp_volume(g s:M)(U:ℝ):
    gramVolume (warpProduct g s U)=exp (-10*U/3)*gramVolume g*gramVolume s:=by
  unfold gramVolume
  rw [actual_warp_det,abs_mul,abs_mul,abs_of_pos (exp_pos _),sqrt_mul (mul_nonneg (exp_pos _).le (abs_nonneg _)),
      sqrt_mul (exp_pos _).le]
  have Q:exp (-20*U/3)=(exp (-10*U/3))^2:=by
    rw [←exp_natCast_mul];norm_num;congr 1;ring
  rw [Q,Real.sqrt_sq_eq_abs,abs_of_pos (exp_pos _)]

def actualThreeActionDensity(g s:M)(U φ:ℝ)(H F:Form3 I):ℝ:=
  -(gramVolume (warpProduct g s U)*weightedNorm (warpProduct g s U) φ (lift3 H) (lift3 F))/12

theorem actual_density_reduction {g s:M}(hg:g.det≠0)(hs:s.det≠0)(U φ:ℝ)(H F:Form3 I):
    actualThreeActionDensity g s U φ H F=
      gramVolume g*gramVolume s*(-exp (20*U/3)*weightedNorm g φ H F/12):=by
  unfold actualThreeActionDensity
  rw [actual_warp_volume,actual_warp_full_norm hg hs]
  calc _=gramVolume g*gramVolume s*(-(exp (-10*U/3)*exp (10*U))*weightedNorm g φ H F/12):=by ring
       _=_:=by rw [←exp_add,show -10*U/3+10*U=20*U/3 by ring]

theorem actual_breathing_density_variation {g s:M}(hg:g.det≠0)(hs:s.det≠0)
    (U φ:ℝ)(H F:Form3 I):
    HasDerivAt (fun u=>actualThreeActionDensity g s u φ H F)
      (gramVolume g*gramVolume s*(-5/9*exp (20*U/3)*weightedNorm g φ H F)) U:=by
  have A:(fun u=>actualThreeActionDensity g s u φ H F)=fun u=>
      gramVolume g*gramVolume s*(-exp (20*u/3)*weightedNorm g φ H F/12):=
    funext fun u=>actual_density_reduction hg hs u φ H F
  rw [A]
  have D:=((hasDerivAt_id' U).const_mul 20).div_const 3
  apply (((D.exp.neg.mul_const (weightedNorm g φ H F)).div_const 12).const_mul
    (gramVolume g*gramVolume s)).congr_deriv
  ring

#print axioms actual_warp_full_norm
#print axioms actual_warp_volume
#print axioms actual_density_reduction
#print axioms actual_breathing_density_variation
end AdS5CFT4.Gauge.IIBProduct.ThreeForm

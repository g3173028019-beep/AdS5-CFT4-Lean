import Mathlib
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
/-! Actual real long-line superblock of Cavaglià–Gromov–Julius–Preti
(arXiv:2203.09556, Eq.2.28). The genuine ₂F₁ series of arbitrary real
Δ>1 is positive and uniformly bounded on the bootstrap half interval.
This supplies the endpoint bounds for its integrated linear functionals. -/
noncomputable section
open Real Finset FormalMultilinearSeries Polynomial
open scoped ENNReal Topology
namespace AdS5CFT4.Localization.DefectBootstrap

def hg(Δ:ℝ):FormalMultilinearSeries ℝ ℝ ℝ:=ordinaryHypergeometricSeries ℝ (Δ+1) (Δ+2) (2*Δ+4)
def hc(Δ:ℝ)(k:ℕ):ℝ:=ordinaryHypergeometricCoefficient (Δ+1) (Δ+2) (2*Δ+4) k
def H(Δ x:ℝ):ℝ:=(hg Δ).sum x
def long(Δ x:ℝ):ℝ:= -x^(Δ+1)/(Δ-1)*H Δ x

theorem coeff_pos {Δ:ℝ}(D:1<Δ)(k:ℕ):0<hc Δ k:=by
  unfold hc ordinaryHypergeometricCoefficient
  have A:=ascPochhammer_pos k (Δ+1) (by linarith)
  have B:=ascPochhammer_pos k (Δ+2) (by linarith)
  have C:=ascPochhammer_pos k (2*Δ+4) (by linarith)
  positivity
theorem coeff_zero(Δ:ℝ):hc Δ 0=1:=by simp [hc,ordinaryHypergeometricCoefficient]
theorem radius {Δ:ℝ}(D:1<Δ):(hg Δ).radius=1:=by
  unfold hg
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro n
  have P:(0:ℝ)≤(n:ℝ):=Nat.cast_nonneg n
  exact ⟨by linarith,by linarith,by linarith⟩

theorem H_series {Δ:ℝ}(D:1<Δ){x:ℝ}(X:|x|<1):
    HasSum (fun k↦hc Δ k*x^k) (H Δ x):=by
  have R:‖x‖ₑ<(hg Δ).radius:=by
    rw [radius D]
    apply ENNReal.coe_lt_coe.mpr
    change ‖x‖<1
    simpa [Real.norm_eq_abs] using X
  simpa only [H,hg,ordinaryHypergeometricSeries_apply_eq,smul_eq_mul,hc] using (hg Δ).hasSum (x:=x) (by simpa using R)

theorem H_measurable(Δ:ℝ):Measurable (H Δ):=by
  have E:(H Δ)=(fun x:ℝ↦∑'k,hc Δ k*x^k):=by
    funext x;unfold H hg
    simpa only [hc,smul_eq_mul] using ordinaryHypergeometric_sum_eq (Δ+1) (Δ+2) (2*Δ+4) x
  rw [E]
  exact Measurable.tsum (fun k↦by fun_prop)

theorem H_half_bounds {Δ x:ℝ}(D:1<Δ)(X:0≤x)(Y:x≤1/2):
    1 ≤ H Δ x ∧ H Δ x ≤ H Δ (1/2):=by
  have A:HasSum (fun k↦hc Δ k*x^k) (H Δ x):=H_series D (by rw [abs_of_nonneg X];linarith)
  have B:HasSum (fun k↦hc Δ k*(1/2:ℝ)^k) (H Δ (1/2)):=H_series D (by norm_num)
  have C (k:ℕ):0 ≤ hc Δ k*x^k:=mul_nonneg (coeff_pos D k).le (pow_nonneg X _)
  refine ⟨?_,?_⟩
  · have E:=A.summable.le_tsum 0 (fun k _↦C k)
    rw [A.tsum_eq] at E
    simpa [coeff_zero] using E
  · rw [←A.tsum_eq,←B.tsum_eq]
    apply A.summable.tsum_le_tsum _ B.summable
    intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X Y k) (coeff_pos D k).le

theorem long_negative{Δ x:ℝ}(D:1<Δ)(X:0<x)(Y:x≤1/2):long Δ x<0:=by
  have A:= (H_half_bounds D X.le Y).1
  have B:0<x^(Δ+1):=Real.rpow_pos_of_pos X _
  have C:0<Δ-1:=by linarith
  unfold long
  have E:0<x^(Δ+1)/(Δ-1)*H Δ x:=by positivity
  rw [neg_div,neg_mul]
  exact neg_lt_zero.mpr E

#print axioms H_series
#print axioms H_half_bounds
#print axioms long_negative
end AdS5CFT4.Localization.DefectBootstrap

import AdS5CFT4.Gauge.NonAbelianWilsonAction
import AdS5CFT4.Gauge.NonAbelianWilsonDuhamel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Actual SO6 fundamental-vector finite-cutoff dressing Ward and
Duhamel flux insertion. The local gauge family is the actual matrix
exponential of a C¹ skew generator Λ(z), not a formal arbitrary
unitary label. Its determinant +1 is independently tied to the
already constructed constant skew transport. The derivative of
the boundary field is the true ℝ⁶ infinitesimal R rotation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Matrix Set Filter NormedSpace
open scoped Matrix.Norms.Operator Topology Interval

def mulVecC (ψ:Vec6):M→L[ℝ]Vec6:=
  LinearMap.toContinuousLinearMap
    { toFun:=fun X=>X*ᵥψ
      map_add':=fun X Y=>Matrix.add_mulVec X Y ψ
      map_smul':=fun c X=>by simp [Matrix.smul_mulVec] }

theorem generator_momentum_jet (B P J Λ dΛ:M)(φ p:Vec6):
    HasDerivAt (fun ε:ℝ=>generator B (P+ε • J) Λ dΛ φ p)
      (pair J (dΛ+bracket Λ B)) 0:=by
  have E (ε:ℝ):generator B (P+ε • J) Λ dΛ φ p=
      generator B P Λ dΛ φ p+ε*pair J (dΛ+bracket Λ B):=by
    unfold generator
    rw [pair_add_left,pair_smul_left]
    ring
  simp_rw [E]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (pair J (dΛ+bracket Λ B))).const_add
    (generator B P Λ dΛ φ p))

theorem generator_matter_momentum_jet (B P Λ dΛ:M)(φ p χ:Vec6):
    HasDerivAt (fun ε:ℝ=>generator B P Λ dΛ φ (p+ε • χ))
      (dotProduct χ (Λ*ᵥφ)) 0:=by
  have E (ε:ℝ):generator B P Λ dΛ φ (p+ε • χ)=
      generator B P Λ dΛ φ p+ε*dotProduct χ (Λ*ᵥφ):=by
    unfold generator
    rw [add_dotProduct,smul_dotProduct]
    ring
  simp_rw [E]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (dotProduct χ (Λ*ᵥφ))).const_add
    (generator B P Λ dΛ φ p))

def expGauge (Λ:ℝ→M)(ε s:ℝ):M:=exp (ε • Λ s)
def expGaugeInv (Λ:ℝ→M)(ε s:ℝ):M:=exp ((-ε) • Λ s)
def expGaugeD (Λ:ℝ→M)(ε:ℝ):ℝ→M:=deriv (expGauge Λ ε)

theorem actual_constant_exp (X:M){s:ℝ}(hs:0≤s):
    U (fun _=>X) s=exp (s • X):=by
  have D (t:ℝ)(ht:t∈Icc 0 s):HasDerivWithinAt (fun t:ℝ=>exp (t • X))
      (X*exp (t • X)) (Icc 0 s) t:=(hasDerivAt_exp_smul_const' X t).hasDerivWithinAt
  exact (forward_unique continuous_const hs (by simp) D ⟨hs,le_rfl⟩).symm

theorem actual_exp_SO6 (X:M)(skew:Xᵀ= -X)(ε:ℝ):
    (exp (ε • X)).det=1 ∧ (exp (ε • X))ᵀ*exp (ε • X)=1:=by
  rcases le_total 0 ε with h|h
  · rw [←actual_constant_exp X h]
    exact ⟨actual_SO6_det continuous_const (fun _=>skew) h ⟨h,le_rfl⟩,
      (actual_SO6_orthogonality continuous_const (fun _=>skew) h ⟨h,le_rfl⟩).1⟩
  · have hp:0≤-ε:=neg_nonneg.mpr h
    have E:exp (ε • X)=U (fun _=> -X) (-ε):=by rw [actual_constant_exp (-X) hp,smul_neg,neg_smul,neg_neg]
    rw [E]
    have sk:(-X)ᵀ= -(-X):=by rw [transpose_neg,skew]
    exact ⟨actual_SO6_det continuous_const (fun _=>sk) hp ⟨hp,le_rfl⟩,
      (actual_SO6_orthogonality continuous_const (fun _=>sk) hp ⟨hp,le_rfl⟩).1⟩

theorem exp_gauge_inverse (Λ:ℝ→M)(ε s:ℝ):
    expGauge Λ ε s*expGaugeInv Λ ε s=1 ∧ expGaugeInv Λ ε s*expGauge Λ ε s=1:=by
  unfold expGauge expGaugeInv
  rw [neg_smul]
  constructor
  · have H:=NormedSpace.exp_add_of_commute (Commute.refl (ε • Λ s)).neg_right
    rw [add_neg_cancel,exp_zero] at H
    exact H.symm
  · have H:=NormedSpace.exp_add_of_commute (Commute.refl (ε • Λ s)).neg_left
    rw [neg_add_cancel,exp_zero] at H
    exact H.symm

theorem exp_gauge_smooth {Λ:ℝ→M}(C:ContDiff ℝ 1 Λ)(ε:ℝ):ContDiff ℝ 1 (expGauge Λ ε):=by
  have E:ContDiff ℝ 1 (exp:M→M):=AnalyticOnNhd.contDiff (fun x _=>NormedSpace.exp_analytic (𝕂:=ℝ) x)
  unfold expGauge
  exact E.comp (C.const_smul ε)

theorem actual_boundary_generator {B Λ:ℝ→M}(CB:Continuous B)(CΛ:ContDiff ℝ 1 Λ)
    {s:ℝ}(hs:0≤s)(ψ:Vec6):
    HasDerivAt (fun ε:ℝ=>dressedVector
      (transform B (expGauge Λ ε) (expGaugeInv Λ ε) (expGaugeD Λ ε))
      s (expGauge Λ ε s*ᵥψ))
      (Λ 0*ᵥdressedVector B s ψ) 0:=by
  have E:(fun ε:ℝ=>dressedVector
      (transform B (expGauge Λ ε) (expGaugeInv Λ ε) (expGaugeD Λ ε)) s (expGauge Λ ε s*ᵥψ))=
      (fun ε:ℝ=>expGauge Λ ε 0*ᵥdressedVector B s ψ):=by
    funext ε
    have D:=exp_gauge_smooth CΛ ε
    have Dinv:ContDiff ℝ 1 (expGaugeInv Λ ε):=exp_gauge_smooth CΛ (-ε)
    exact actual_vector_boundary CB D.continuous Dinv.continuous D.continuous_deriv_one
      (fun t=>(D.differentiable (by norm_num) t).hasDerivAt) hs
      (fun t _=>exp_gauge_inverse Λ ε t) ⟨hs,le_rfl⟩ ψ
  rw [E]
  have H:HasDerivAt (fun ε:ℝ=>expGauge Λ ε 0) (Λ 0) 0:=by
    unfold expGauge
    have J:=hasDerivAt_exp_smul_const' (Λ 0) (0:ℝ)
    rw [zero_smul,exp_zero,mul_one] at J
    exact J
  exact (mulVecC (dressedVector B s ψ)).hasFDerivAt.comp_hasDerivAt 0 H

theorem actual_dressed_electric_insertion {B J:ℝ→M}(CB:Continuous B)(CJ:Continuous J)
    {s:ℝ}(hs:0≤s)(ψ:Vec6):
    HasDerivAt (fun ε:ℝ=>dressedVector (shifted B J ε) s ψ)
      (-((∫t in (0:ℝ)..s,V B t*J t*U B t)*ᵥdressedVector B s ψ)) 0:=by
  have D:= (mulVecC ψ).hasFDerivAt.comp_hasDerivAt 0 (physical_electric_insertion CB CJ hs)
  unfold dressedVector
  change HasDerivAt (fun ε:ℝ=>V (shifted B J ε) s*ᵥψ)
      (-((∫t in (0:ℝ)..s,V B t*J t*U B t)*V B s)*ᵥψ) 0 at D
  simpa only [Matrix.neg_mulVec,←Matrix.mulVec_mulVec] using D

#print axioms actual_exp_SO6
#print axioms actual_boundary_generator
#print axioms actual_dressed_electric_insertion
end AdS5CFT4.Gauge.NonAbelianWilson

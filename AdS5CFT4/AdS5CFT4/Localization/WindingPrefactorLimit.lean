import AdS5CFT4.Localization.WindingSaddleWilson
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! # Matrix-model prefactor at fixed positive high-winding κ
The actual source is exactly t_N²=4 N κ², and the SU(N) center factor
is retained. This does not differentiate a logarithmic rate. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.HighWinding
def radius (κ : ℝ) : ℝ := exp (-(2*arsinh κ))
def gammaRate (κ : ℝ) : ℝ := 2*(κ*sqrt (1+κ^2)+arsinh κ)
def prefactor (κ : ℝ) : ℝ :=
  (1/(4*κ^2))*sqrt (π/(sqrt (1+κ^2)/κ/2))/(2*π)
theorem radius_pos (κ : ℝ) : 0<radius κ := exp_pos _
theorem radius_lt {κ : ℝ} (hκ : 0<κ) : radius κ<1 :=
  exp_lt_one_iff.mpr (by linarith [arsinh_pos_iff.mpr hκ])
theorem radius_identities {κ : ℝ} (hκ : 0<κ) :
    windingArgument (radius κ)=4*κ^2 ∧
    windingVar (radius κ)=sqrt (1+κ^2)/κ ∧
    windingExponent (radius κ)=gammaRate κ := by
  let u := arsinh κ
  let x := exp u
  have X : x≠0 := (exp_pos u).ne'
  have H : sinh u=κ := sinh_arsinh κ
  have J : cosh u=sqrt (1+κ^2) := cosh_arsinh κ
  have R : radius κ=(x^2)⁻¹ := by
    unfold radius x u
    rw [Real.exp_neg,←Real.exp_natCast_mul]
    norm_num
  have L : log (radius κ)= -(2*u) := log_exp _
  have N : 1-(x^2)⁻¹≠0 := by rw [←R];linarith [radius_lt hκ]
  refine ⟨?_,?_,?_⟩
  · unfold windingArgument;rw [R,←H]
    rw [sinh_eq,exp_neg];change _=4*((x-x⁻¹)/2)^2
    field_simp [X];ring
  · unfold windingVar;rw [R,←J,←H,sinh_eq,cosh_eq,exp_neg]
    change (1+(x^2)⁻¹)/(1-(x^2)⁻¹)=((x+x⁻¹)/2)/((x-x⁻¹)/2)
    have Q : (x-x⁻¹)/2≠0 := by
      change (exp u-(exp u)⁻¹)/2≠0
      rw [←exp_neg,←sinh_eq,H];exact hκ.ne'
    field_simp [X,N,Q] 
  · unfold windingExponent gammaRate windingArgument
    change (1-radius κ)^2/radius κ/2+1-radius κ-log (radius κ)=2*(κ*sqrt (1+κ^2)+u)
    rw [L,R,←J,←H,sinh_eq,cosh_eq,exp_neg]
    change ((1-(x^2)⁻¹)^2/(x^2)⁻¹)/2+1-(x^2)⁻¹-(-(2*u))=
      2*(((x-x⁻¹)/2)*((x+x⁻¹)/2)+u)
    field_simp [X];ring
theorem radial_prefactor {r : ℝ} (hr : 0<r) (hr' : r<1) :
    Tendsto (windingScaled r) atTop
      (𝓝 (r/(1-r)^2*sqrt (π/(windingVar r/2))/(2*π))) := by
  have L := (scaled_integral_limit hr.le hr').comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have K := Complex.continuous_re.continuousAt.tendsto.comp L
  simp only [Function.comp_def,Complex.ofReal_re] at K
  apply (K.div_const (2*π)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [exact_scaled_wilson hr hr' (by omega : 0<N),Complex.ofReal_re]
  field_simp [pi_ne_zero]
def physicalSource (κ : ℝ) (N : ℕ) : ℝ := sqrt ((N:ℝ)*4*κ^2)
def physicalScaled (κ : ℝ) (N : ℕ) : ℝ :=
  sqrt N*(N:ℝ)*Real.exp (-N*gammaRate κ)*wilson N (physicalSource κ N)
def physicalScaledSU (κ : ℝ) (N : ℕ) : ℝ :=
  sqrt N*(N:ℝ)*Real.exp (-N*gammaRate κ)*wilsonSU N (physicalSource κ N)
theorem actual_U_prefactor {κ : ℝ} (hκ : 0<κ) :
    Tendsto (physicalScaled κ) atTop (𝓝 (prefactor κ)) := by
  obtain ⟨A,V,E⟩ := radius_identities hκ
  have H := radial_prefactor (radius_pos κ) (radius_lt hκ)
  have P : radius κ/(1-radius κ)^2=1/(4*κ^2) := by
    rw [←A];unfold windingArgument
    field_simp [(radius_pos κ).ne',show 1-radius κ≠0 by linarith [radius_lt hκ]]
  rw [P,V] at H
  apply H.congr'
  filter_upwards [] with N
  unfold physicalScaled windingScaled windingSource physicalSource
  rw [E,A,show (N:ℝ)*(4*κ^2)=N*4*κ^2 by ring]
theorem actual_SU_prefactor {κ : ℝ} (hκ : 0<κ) :
    Tendsto (physicalScaledSU κ) atTop (𝓝 (Real.exp (-2*κ^2)*prefactor κ)) := by
  have H := (actual_U_prefactor hκ).const_mul (Real.exp (-2*κ^2))
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have P : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  unfold physicalScaledSU physicalScaled
  rw [wilsonSU_factor _ (by omega : 0<N),physicalSource,sq_sqrt (by positivity)]
  have E : -((N:ℝ)*4*κ^2)/(2*N)=-2*κ^2 := by field_simp [P];ring
  rw [E]
  ring
#print axioms actual_U_prefactor
#print axioms actual_SU_prefactor
end AdS5CFT4.Localization.HighWinding

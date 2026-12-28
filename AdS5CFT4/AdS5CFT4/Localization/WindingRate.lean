import AdS5CFT4.Localization.WindingLaguerre
import AdS5CFT4.Localization.Center
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! # k-wound circular Wilson loop in the fixed κ=k√λ/(4N) regime
The source may approach this scale along arbitrary rank sequences. This
is the genuine single trace Tr exp(kM), not a symmetric-character
replacement; no isolated-eigenvalue or saddle assumption is needed. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.HighWinding

def density (κ : ℝ) := 2*(κ*sqrt (1+κ^2)+arsinh κ)
def overlap (u : ℝ) := 1-exp (-(2*u))

private theorem rapidity {u : ℝ} (hu : 0<u) :
    0<overlap u ∧ overlap u<1 ∧
    (overlap u)^2/(1-overlap u)=4*sinh u^2 ∧
    (4*sinh u^2)/2+overlap u-log (1-overlap u)=2*(sinh u*cosh u+u) := by
  let r := exp u
  have pos : 0<r := exp_pos u
  have e : exp (-(2*u)) = (r^2)⁻¹ := by rw [exp_neg];unfold r;rw [←exp_natCast_mul];push_cast;rfl
  have h : exp (-(2*u))<1 := exp_lt_one_iff.mpr (by linarith)
  have J : 1-overlap u=exp (-(2*u)) := by unfold overlap;ring
  refine ⟨sub_pos.mpr h,by unfold overlap;linarith [exp_pos (-(2*u))],?_,?_⟩
  · rw [J];unfold overlap
    rw [e,sinh_eq,exp_neg];change _=4*((r-r⁻¹)/2)^2
    field_simp;ring
  · rw [J,log_exp];unfold overlap;rw [e,sinh_eq,cosh_eq,exp_neg]
    change 4*((r-r⁻¹)/2)^2/2+(1-(r^2)⁻¹)-(-(2*u))=2*((r-r⁻¹)/2*((r+r⁻¹)/2)+u)
    field_simp;ring

theorem winding_U {κ : ℝ} (hκ : 0<κ) (t : ℕ → ℝ)
    (coupling : Tendsto (fun N : ℕ ↦ t N^2/N) atTop (𝓝 (4*κ^2))) :
    Tendsto (fun N : ℕ ↦ log (wilson N (t N))/N) atTop (𝓝 (density κ)) := by
  let u := arsinh κ
  have hu : 0<u := arsinh_pos_iff.mpr hκ
  obtain ⟨p,q,a,e⟩ := rapidity hu
  let A := fun N : ℕ ↦ t N^2/N
  have s : sinh u=κ := sinh_arsinh _
  have T : Tendsto A atTop (𝓝 ((overlap u)^2/(1-overlap u))) := by rwa [a,s]
  have L := extensive_laguerre p q A T
  have J : Tendsto (fun N : ℕ ↦ log (N:ℝ)/N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have H := ((coupling.div_const 2).add L).sub J
  have E : (4*κ^2)/2+(overlap u-log (1-overlap u))=density κ := by
    rw [←s,←add_sub_assoc,e];unfold density;rw [s,←cosh_arsinh]
  rw [sub_zero,E] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  have n : (0:ℝ)<N := by exact_mod_cast hn
  have m : N*A N=t N^2 := by unfold A;field_simp
  have z := assoc_pos hn (sq_nonneg (t N))
  rw [wilson_associated,log_div (mul_pos (exp_pos _) z).ne' n.ne',
    log_mul (exp_pos _).ne' z.ne',log_exp,m];ring

theorem winding_SU {κ : ℝ} (hκ : 0<κ) (t : ℕ → ℝ)
    (coupling : Tendsto (fun N : ℕ ↦ t N^2/N) atTop (𝓝 (4*κ^2))) :
    Tendsto (fun N : ℕ ↦ log (wilsonSU N (t N))/N) atTop (𝓝 (density κ)) := by
  have K := (coupling.div_const 2).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have H := (winding_U hκ t coupling).sub K
  simp only [mul_zero,sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  have n : (0:ℝ)<N := by exact_mod_cast hn
  have W : 0<wilson N (t N) := by rw [wilson_associated];exact div_pos (mul_pos (exp_pos _) (assoc_pos hn (sq_nonneg _))) n
  rw [wilsonSU_factor _ hn,log_mul (exp_pos _).ne' W.ne',log_exp];ring
#print axioms winding_SU
end AdS5CFT4.Localization.HighWinding

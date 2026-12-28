import AdS5CFT4.Protected.ScalarKLDensity
import AdS5CFT4.Protected.ScalarBoundaryFlux
import AdS5CFT4.Protected.BFSourceResponse

/-! Absolute spectral readout of independently normalized AdS₅
scalar boundary responses. Ordinary Δ>2 source and BF logarithmic
source Δ=2 are kept separate; their two-point normalizations are
not obtained by substituting Δ=2 into the ordinary prefactor.
The overall five-dimensional kinetic coefficient is independent. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Filter
open scoped Topology
def standardCoeff(d:ℝ):ℝ:=(2*d-4)*(d-1)*(d-2)/π^2
def bfCoeff:ℝ:=1/(2*π^2)
def bulkDensity(d μ:ℝ):ℝ:=standardCoeff d*density d μ
def bfDensity(μ:ℝ):ℝ:=bfCoeff*density 2 μ
theorem bulk_density_formula(d μ:ℝ)(hd:2<d):
    bulkDensity d μ=(2*d-4)*16/(4^d*Real.Gamma (d-2)*Real.Gamma (d-1))*μ^(d-2):=by
  unfold bulkDensity standardCoeff density rhoFactor
  have G₁:Real.Gamma d=(d-1)*Real.Gamma (d-1):=by
    have G:=Real.Gamma_add_one (show d-1≠0 by linarith)
    rwa [show d-1+1=d by ring] at G
  have G₂:Real.Gamma (d-1)=(d-2)*Real.Gamma (d-2):=by
    have G:=Real.Gamma_add_one (show d-2≠0 by linarith)
    rwa [show d-2+1=d-1 by ring] at G
  rw [G₁]
  have E:(d-1)*Real.Gamma (d-1)=(d-1)*(d-2)*Real.Gamma (d-2):=by rw [G₂];ring
  rw [E]
  have A:Real.Gamma (d-2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have B:Real.Gamma (d-1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  field_simp [A,B,pi_pos.ne',show d-2≠0 by linarith,show d-1≠0 by linarith] <;>ring
theorem BF_spectral(μ:ℝ)(hμ:0<μ):bfDensity μ=1/2:=by
  unfold bfDensity bfCoeff density rhoFactor
  norm_num [Real.Gamma_nat_eq_factorial]
  field_simp [pi_pos.ne'] <;>ring
theorem massless_bulk_spectral(μ:ℝ):bulkDensity 4 μ=μ^2/8:=by
  rw [bulk_density_formula 4 μ (by norm_num)]
  norm_num [Real.Gamma_nat_eq_factorial] <;>ring
theorem actual_standard_bulk_spectral{d:ℝ}(hd:2<d){x y:AdS5CFT4.Protected.Witten.E4}(hxy:x≠y):
    Tendsto (fun z=>AdS5CFT4.Protected.Witten.flux d z (dist x y^2)) (𝓝[>] (0:ℝ))
      (𝓝 (∫μ:ℝ in Ioi 0,bulkDensity d μ*massive (dist x y^2) μ)):=by
  have hQ:0<dist x y^2:=sq_pos_of_pos (dist_pos.mpr hxy)
  have E:(∫μ:ℝ in Ioi 0,bulkDensity d μ*massive (dist x y^2) μ)=standardCoeff d*(dist x y^2)^(-d):=by
    unfold bulkDensity
    simp_rw [mul_assoc]
    rw [integral_const_mul,separated_KL _ d hQ (by linarith)]
  rw [E]
  have R:(dist x y^2)^(-d)=1/(dist x y)^(2*d):=by
    rw [Real.rpow_neg hQ.le,←Real.rpow_natCast,←Real.rpow_mul dist_nonneg]
    push_cast;rw [one_div]
  rw [R]
  have J:standardCoeff d*(1/(dist x y)^(2*d))=(2*d-4)*((d-1)*(d-2)/π^2)/(dist x y)^(2*d):=by unfold standardCoeff;ring
  rw [J];exact AdS5CFT4.Protected.Witten.separated_two_point hd hxy
theorem actual_BF_bulk_spectral{x y:AdS5CFT4.Protected.Witten.E4}(hxy:x≠y):
    Tendsto (fun z=>AdS5CFT4.Protected.Witten.BF.flux z (dist x y^2)) (𝓝[>] (0:ℝ))
      (𝓝 (∫μ:ℝ in Ioi 0,bfDensity μ*massive (dist x y^2) μ)):=by
  have hQ:0<dist x y^2:=sq_pos_of_pos (dist_pos.mpr hxy)
  have E:(∫μ:ℝ in Ioi 0,bfDensity μ*massive (dist x y^2) μ)=bfCoeff*(dist x y^2)^(-(2:ℝ)):=by
    unfold bfDensity
    simp_rw [mul_assoc]
    rw [integral_const_mul,separated_KL _ 2 hQ (by norm_num)]
  rw [E]
  have J:bfCoeff*(dist x y^2)^(-(2:ℝ))=1/(2*π^2*dist x y^4):=by unfold bfCoeff;rw [Real.rpow_neg hQ.le];norm_num;field_simp [dist_ne_zero.mpr hxy,Real.pi_pos.ne'] <;>ring
  rw [J];exact AdS5CFT4.Protected.Witten.BF.separated_response hxy
#print axioms actual_standard_bulk_spectral
#print axioms actual_BF_bulk_spectral
#print axioms BF_spectral
#print axioms massless_bulk_spectral
end AdS5CFT4.Protected.ScalarKL

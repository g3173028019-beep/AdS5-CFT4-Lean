import AdS5CFT4.Localization.D3Electric
import AdS5CFT4.Localization.WindingRate
/-! # The independent Wilson D3 / multiply-wound matrix-model test
k is quantized electric displacement. The matrix proof takes an
integer winding sequence and real b=√λ, not an artificial continuous
power of a character. The disk counterterm is on its actual cutoff
worldsheet. No quantum D3 fluctuation or symmetric-representation
identity follows merely from the multiply-wound calculation. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonD3
open HighWinding

def kappa (N k : ℕ) (b : ℝ) := (k:ℝ)*b/(4*N)
def source (N k : ℕ) (b : ℝ) := (k:ℝ)*b/(2*sqrt N)

theorem source_scaling {N : ℕ} (hn : 0<N) (k : ℕ) (b : ℝ) :
    source N k b^2/N=4*(kappa N k b)^2 := by
  have n : 0<(N:ℝ) := by exact_mod_cast hn
  unfold source kappa;rw [div_pow,mul_pow (2:ℝ),sq_sqrt n.le];field_simp;ring

theorem wound_matrix {κ : ℝ} (hκ : 0<κ) (k : ℕ → ℕ) (b : ℕ → ℝ)
    (charge : Tendsto (fun N ↦ kappa N (k N) (b N)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ ↦ log (wilsonSU N (source N (k N) (b N)))/N) atTop (𝓝 (density κ)) := by
  apply winding_SU hκ
  apply ((charge.pow 2).const_mul 4).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn using (source_scaling hn (k N) (b N)).symm

theorem physical_leaf {κ : ℝ} (hκ : 0<κ) :
    deriv (fun u ↦ energy u κ) (arsinh κ)=0 ∧
    field (arsinh κ) κ = 1/(sqrt (1+κ^2)) ∧ energy (arsinh κ) κ=density κ/4 := by
  have hu := arsinh_pos_iff.mpr hκ
  have A := saddle_amplitude hu.le
  have E := saddle_energy hu.le
  rw [sinh_arsinh,cosh_arsinh] at A E
  exact ⟨(stationary_iff hu hκ).2 (sinh_arsinh _),by rw [field,A];field_simp,by rw [E,density];ring⟩

theorem renormalized_probe {L gs α r R κ : ℝ} (hL : 0<L) (hg : 0<gs) (hα : 0<α)
    (hr : 0<r) (hR : 0<R) (hκ : 0<κ) {N : ℕ} (hN : 0<N)
    (flux : AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N) :
    (∀ k : ℕ, κ=kappa N k (L^2/α) → scale L gs α*(2*π*α/L^2)*κ=k) ∧
    Tendsto (fun ε ↦ -scale L gs α*energy (arsinh κ) κ*WilsonDisk.renArea R ε/N)
      (𝓝[>] (0:ℝ)) (𝓝 (density κ)) := by
  have S := calibrated_scale hg hα hr N flux
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  constructor
  · intro k e;rw [S,e,kappa];field_simp;ring
  · have H := ((WilsonDisk.renArea_limit hR).const_mul (-scale L gs α*energy (arsinh κ) κ)).div_const (N:ℝ)
    convert H using 2
    rw [S,(physical_leaf hκ).2.2];field_simp;ring

#print axioms wound_matrix
#print axioms renormalized_probe
end AdS5CFT4.Localization.WilsonD3

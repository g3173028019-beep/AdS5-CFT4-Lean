import AdS5CFT4.Localization.MatrixGapWords
import AdS5CFT4.Localization.BarnesAverage
import AdS5CFT4.Localization.MassQuartic
/-! # First non-planar correction of the actual integrated sphere observable
The 2/(7N²) term is derived from the finite joint measure by a polynomial
loop equation, not inserted as a rank-dependent parameter or fitted. -/
open Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassNonplanar
open MassKernel MassPairs MassQuartic MassModular BarnesAverage BarnesExpansion MatrixGapWords

def a (N : ℕ) (s : ℝ) := 4*(N:ℝ)*s^2
def through3 (N : ℕ) (s : ℝ) := ((N:ℝ)^2-1)*
  ((3/2)*moment 3*a N s-(75/8)*moment 5*(a N s)^2+(735/16)*moment 7*(a N s)^3)
def firstHandle (N : ℕ) := -(6615/32)*((N:ℝ)^2-1)*(1+2/(7*(N:ℝ)^2))*moment 9

theorem low_four {N : ℕ} (hN : 0<N) (s : ℝ) :
    approxP N 4 s=through3 N s+firstHandle N*(a N s)^4 := by
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  norm_num [approxP,Finset.sum_range_succ,coef,coefficient,c,through3,firstHandle,a,
    measured_pair_two hN,pair_four hN,gap6,gap8]
  field_simp;ring

theorem remainder {N : ℕ} (hN : 0<N) (s : ℝ) :
    0 ≤ G N s-(through3 N s+firstHandle N*(a N s)^4) ∧
    G N s-(through3 N s+firstHandle N*(a N s)^4) ≤ 165*s^10*moment 11*P N 10 := by
  have H := all_order N (by decide : 1≤4) s
  rw [low_four hN] at H
  norm_num [c] at H
  constructor <;> linarith only [H.1,H.2]

theorem four_loop {N : ℕ} (hN : 0<N) :
    Tendsto (fun s : ℝ ↦(G N s-through3 N s)/(a N s)^4) (𝓝[≠] 0) (𝓝 (firstHandle N)) := by
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  let D := 165*moment 11*P N 10/(4*N)^4
  have U : Tendsto (fun s : ℝ ↦firstHandle N+D*s^2) (𝓝[≠] 0) (𝓝 (firstHandle N)) := by
    have C : Continuous (fun s : ℝ ↦firstHandle N+D*s^2) := by fun_prop
    have T := (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
    simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero] using T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    have A : 0<a N s := by unfold a;positivity
    exact (le_div_iff₀ (pow_pos A _)).2 (by linarith only [(remainder hN s).1])
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    have A : 0<a N s := by unfold a;positivity
    apply (div_le_iff₀ (pow_pos A _)).2
    have E : D*s^2*(a N s)^4=165*s^10*moment 11*P N 10 := by unfold D a;field_simp <;> ring
    rw [add_mul,E];linarith only [(remainder hN s).2]
#print axioms four_loop
end AdS5CFT4.Localization.MassNonplanar

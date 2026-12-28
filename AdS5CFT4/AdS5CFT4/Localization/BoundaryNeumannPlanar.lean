import AdS5CFT4.Localization.BoundaryNeumannFree
import AdS5CFT4.Localization.BoundaryNeumannBarnes
/-! The physical ordered large-color limit holds at each fixed
positive 't Hooft coupling, from the exact originally integrated
free energy and the independently controlled Barnes product.
Comparison with the single-NS5 supergravity answer (5.29) of
arXiv:2010.14520 is a physical input, not an independent construction
of that warped ten-dimensional geometry. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BoundaryNeumann
def tWidth (n:ℕ)(lam:ℝ):ℝ:=sqrt (lam/(8*π^2*n))
theorem widthCoupling {n:ℕ}(N:0<n){lam:ℝ}(L:0<lam):
    0<tWidth n lam ∧ couplingSq (tWidth n lam)=lam/n:=by
  unfold tWidth couplingSq
  have P:0<(n:ℝ):=by exact_mod_cast N
  have D:0<lam/(8*π^2*n):=by positivity
  refine ⟨sqrt_pos.2 D,?_⟩
  rw [sq_sqrt D.le];field_simp [pi_ne_zero]
theorem scaled_exact {n:ℕ}(N:0<n){lam:ℝ}(L:0<lam):
    boundaryF n (tWidth n lam)/(n:ℝ)^2=
      -lam/48*(1-(n:ℝ)⁻¹^2)-log lam/4+log (2*π)*(n:ℝ)⁻¹/4-
      ((log (normProduct n)-(n:ℝ)^2/2*log n)/(n:ℝ)^2)/2:=by
  have H:=widthCoupling N L
  have P:0<(n:ℝ):=by exact_mod_cast N
  rw [boundary_exact n H.1,H.2,log_div L.ne' P.ne']
  field_simp [P.ne'] <;> ring
def gravityLeading (lam:ℝ):ℝ:=-lam/48-log lam/4+3/8
theorem planar_match {lam:ℝ}(L:0<lam):
    Tendsto (fun n:ℕ↦boundaryF n (tWidth n lam)/(n:ℝ)^2) atTop
      (𝓝 (gravityLeading lam)):=by
  have I:Tendsto (fun n:ℕ↦(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have A: Tendsto (fun n:ℕ↦ -lam/48*(1-(n:ℝ)⁻¹^2)-log lam/4+log (2*π)*(n:ℝ)⁻¹/4-
      ((log (normProduct n)-(n:ℝ)^2/2*log n)/(n:ℝ)^2)/2) atTop (𝓝 (gravityLeading lam)):=by
    have J:=((tendsto_const_nhds (x:=(1:ℝ))).sub (I.pow 2)).const_mul (-lam/48)
    have K:=((J.sub_const (log lam/4)).add ((I.const_mul (log (2*π))).div_const 4)).sub (Barnes_limit.div_const 2)
    convert K using 1
    unfold gravityLeading;norm_num
  refine A.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  exact (scaled_exact (by omega) L).symm
/- The principal Nahm-pole S-dual physical boundary is identified
by S-duality, θ=0. The following formula is the exact Neumann
endpoint at the dual coupling, not an independent Dirichlet residue. -/
def dualWidth (σ:ℝ):ℝ:=1/(2*π*σ)
theorem dualCoupling {σ:ℝ}(S:0<σ):couplingSq (dualWidth σ)=16*π^2/couplingSq σ:=by
  unfold couplingSq dualWidth
  field_simp [pi_ne_zero,S.ne'] <;> ring
#print axioms planar_match
#print axioms dualCoupling
end AdS5CFT4.Localization.BoundaryNeumann

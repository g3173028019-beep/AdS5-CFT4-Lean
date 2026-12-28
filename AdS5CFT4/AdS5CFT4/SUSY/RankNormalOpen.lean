import AdS5CFT4.SUSY.RankNormalDBI
import AdS5CFT4.Localization.BaryonVertex
/-! Bind the actual coordinate graph and fixed magnetic S2
to the equal open radius used in the previous measured DBI Hessian.
The Lorentz continuation changes only a boundary time sign.
The standard open metric g−F g⁻¹F, string-frame T5 and classical
five-form charge quantization are the stated physical inputs. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankNormal
open Matrix Real
open AdS5CFT4.Localization.RankJumpD5Probe (ads sphere)
def graphJac(q:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 diagonal (fun i=>if i=0 then (sqrt (c q))⁻¹ else 1)
theorem actual_radial_jacobian(q y:ℝ):
 HasDerivAt (fun t:ℝ=>t/sqrt (c q)) (sqrt (c q))⁻¹ y:=by
 simpa [div_eq_mul_inv] using ((hasDerivAt_id' y).mul_const (sqrt (c q))⁻¹)
theorem actual_graph_open(q:ℝ){y:ℝ}(Y:0<y):
 (graphJac q)ᵀ*ads (y/sqrt (c q)) q*graphJac q=
 diagonal (fun _:Fin 4=>c q/y^2):=by
 have P:sqrt (c q)≠0:=(sqrt_pos.mpr (cpos q)).ne'
 have S:sqrt (c q)^2=c q:=sq_sqrt (cpos q).le
 unfold graphJac ads
 rw [diagonal_transpose,diagonal_mul_diagonal,diagonal_mul_diagonal]
 congr 1
 funext i
 by_cases h:i=0 <;>simp [h] <;>field_simp [P,Y.ne'] <;> nlinarith [S,show c q=1+q^2 from rfl]
def sphereMetric(θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1,0;0,(sin θ)^2]
def sphereInverse(θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1,0;0,((sin θ)^2)⁻¹]
def magnetic(q θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=sphere q θ-sphereMetric θ
theorem actual_sphere_inverse(θ:ℝ)(h:sin θ≠0):
 sphereMetric θ*sphereInverse θ=1:=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [sphereMetric,sphereInverse,mul_apply,Fin.sum_univ_two,Matrix.one_apply,h]
theorem actual_open_sphere(q θ:ℝ)(H:sin θ≠0):
 sphereMetric θ-magnetic q θ*sphereInverse θ*magnetic q θ=c q • sphereMetric θ:=by
 ext i j
 fin_cases i <;>fin_cases j <;>
  simp [sphereMetric,sphereInverse,magnetic,sphere,c,mul_apply,Fin.sum_univ_two] <;>
  field_simp [H] <;>ring
def actualK(gs α L q:ℝ):ℝ:=
 4*π*AdS5CFT4.Localization.BaryonVertex.tension5 gs α*L^6*(c q)^2/sqrt (c q)
open AdS5CFT4.Moduli (magneticFiveFlux quantized_flux_iff_charge)
theorem absolute_normalization {gs α L r:ℝ}(G:0<gs)(A:0<α)(R:0<r)
 (N:ℕ)(q:ℝ)(charge:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
 actualK gs α L q=(N:ℝ)*(L^2/α)/(2*π^3)*(c q)^2/sqrt (c q):=by
 have E: L^4=4*π*gs*N*α^2:=(quantized_flux_iff_charge G R 1 (L^4) N).mp charge
 unfold actualK AdS5CFT4.Localization.BaryonVertex.tension5
   AdS5CFT4.Localization.BaryonVertex.mu5
 rw [show L^6=L^2*L^4 by ring,E]
 field_simp [G.ne',A.ne',pi_ne_zero,(sqrt_pos.mpr (cpos q)).ne'] <;>ring
#print axioms actual_graph_open
#print axioms actual_open_sphere
#print axioms absolute_normalization
end AdS5CFT4.SUSY.RankNormal

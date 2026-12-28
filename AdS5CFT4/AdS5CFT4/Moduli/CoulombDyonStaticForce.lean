import AdS5CFT4.Moduli.CoulombDyonStaticModes
/-! Actual leading static long-range interaction of selected
(p,q) root dyons: the complex charge-period inner product competes
with the six-dimensional scalar displacement angle. Roots can
carry different signs, and disjoint colors have no cross force. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonStatic
open StaticForce UpperHalfPlane Real Complex Finset
open AdS5CFT4.Protected.ScalarKL
open scoped BigOperators ComplexConjugate
def periodPair(c d:Charge)(τ:ℍ):ℝ:=((period c τ)*conj (period d τ)).re
def phaseCos(c d:Charge)(τ:ℍ):ℝ:=periodPair c d τ/(‖period c τ‖*‖period d τ‖)
def geometryCos{N:ℕ}(x:Positions N)(a b e f:Fin N):ℝ:=
 dot (unitD (displacement x a b)) (unitD (displacement x e f))
lemma dot_scaled{ι:Type*}[Fintype ι](x y:ℝ)(u v:ι→ℝ):
 dot (fun i=>x*u i) (fun i=>y*v i)=x*y*dot u v:=by
 unfold dot
 rw [mul_sum]
 apply sum_congr rfl;intro i _
 ring
theorem original_EM_pair{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(coupling:g^2=2*π/τ.im)(c d:Charge)(a b e f:Fin N):
 dot (electricSource g τ c a b) (electricSource g τ d e f)+
 dot (magneticSource g c a b) (magneticSource g d e f)=
 g^2*dot (root a b) (root e f)*periodPair c d τ:=by
 unfold electricSource magneticSource
 rw [dot_scaled,dot_scaled,physical_electric_factor,physical_electric_factor,
   physical_magnetic_factor gp τ c coupling,physical_magnetic_factor gp τ d coupling]
 unfold periodPair
 simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
 ring
theorem original_scalar_pair{N:ℕ}(g:ℝ)(τ:ℍ)(c d:Charge)(x:Positions N)(a b e f:Fin N):
 (∑i:Fin N,∑I:Fin 6,scalarSource g τ c x a b i I*scalarSource g τ d x e f i I)=
  g^2*dot (root a b) (root e f)*‖period c τ‖*‖period d τ‖*geometryCos x a b e f:=by
 have E:(∑i:Fin N,∑I:Fin 6,scalarSource g τ c x a b i I*scalarSource g τ d x e f i I)=
  (‖period c τ‖*‖period d τ‖)*(∑i:Fin N,∑I:Fin 6,scalarCharge g x a b i I*scalarCharge g x e f i I):=by
  unfold scalarSource
  simp only [mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro I _
  ring
 rw [E,scalar_source_product]
 unfold geometryCos
 ring
theorem actual_dyon_force{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(coupling:g^2=2*π/τ.im)(c d:Charge)
 (x:Positions N)(a b e f:Fin N){X:P3}(Xn:X≠0):
 dyonPotential g τ c d x a b e f X=(g^2/(4*π*‖X‖))*dot (root a b) (root e f)*
  (periodPair c d τ-‖period c τ‖*‖period d τ‖*geometryCos x a b e f):=by
 unfold dyonPotential dyonCrossCharge
 rw [original_EM_pair gp τ coupling,original_scalar_pair,staticGreen_exact Xn]
 ring
theorem phase_force{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(coupling:g^2=2*π/τ.im)(c d:Charge)
 (hc:c.p≠0∨c.q≠0)(hd:d.p≠0∨d.q≠0)(x:Positions N)(a b e f:Fin N){X:P3}(Xn:X≠0):
 dyonPotential g τ c d x a b e f X=(g^2/(4*π*‖X‖))*dot (root a b) (root e f)*
   (‖period c τ‖*‖period d τ‖)*(phaseCos c d τ-geometryCos x a b e f):=by
 rw [actual_dyon_force gp τ coupling c d x a b e f Xn]
 unfold phaseCos
 have P:0<‖period c τ‖:=norm_pos_iff.mpr (period_nonzero c τ hc)
 have Q:0<‖period d τ‖:=norm_pos_iff.mpr (period_nonzero d τ hd)
 field_simp [P.ne',Q.ne']
 <;>ring
theorem actual_no_force_iff{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(coupling:g^2=2*π/τ.im)(c d:Charge)
 (hc:c.p≠0∨c.q≠0)(hd:d.p≠0∨d.q≠0)(x:Positions N)(a b e f:Fin N){X:P3}(Xn:X≠0):
 dyonPotential g τ c d x a b e f X=0↔
  dot (root a b) (root e f)=0∨phaseCos c d τ=geometryCos x a b e f:=by
 rw [phase_force gp τ coupling c d hc hd x a b e f Xn]
 have R:g^2/(4*π*‖X‖)≠0:=by positivity
 have P:0<‖period c τ‖:=norm_pos_iff.mpr (period_nonzero c τ hc)
 have Q:0<‖period d τ‖:=norm_pos_iff.mpr (period_nonzero d τ hd)
 simp [mul_eq_zero,R,P.ne',Q.ne',sub_eq_zero]
#print axioms actual_dyon_force
#print axioms actual_no_force_iff
end AdS5CFT4.Moduli.DyonStatic

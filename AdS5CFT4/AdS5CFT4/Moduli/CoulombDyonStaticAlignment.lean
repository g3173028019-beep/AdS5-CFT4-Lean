import AdS5CFT4.Moduli.CoulombDyonStaticForce
/-! Actual phase/alignment tests of the leading selected static
dyon force. Mutual nonlocality makes the same-root force strictly
attractive; a common orthonormal charge-plane embedding with the
two actual normalized displacements gives the geometric zero-force
condition. No global quantum BPS or equilibrium claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonStatic
open StaticForce UpperHalfPlane Real Complex Finset
open AdS5CFT4.Protected.ScalarKL
open scoped BigOperators ComplexConjugate
def skew(c d:Charge):ℤ:=c.p*d.q-c.q*d.p
theorem period_cross(c d:Charge)(τ:ℍ):
 ((period c τ)*conj (period d τ)).im=(skew c d:ℝ)*τ.im:=by
 unfold skew
 simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,period_re,period_im,Int.cast_sub,Int.cast_mul]
 ring
theorem strict_phase_of_nonlocal(c d:Charge)(τ:ℍ)(hc:c.p≠0∨c.q≠0)(hd:d.p≠0∨d.q≠0)
 (H:skew c d≠0):phaseCos c d τ<1:=by
 have P:0<‖period c τ‖:=norm_pos_iff.mpr (period_nonzero c τ hc)
 have Q:0<‖period d τ‖:=norm_pos_iff.mpr (period_nonzero d τ hd)
 have N:((period c τ)*conj (period d τ)).im≠0:=by
  rw [period_cross]
  exact mul_ne_zero (by exact_mod_cast H) τ.im_pos.ne'
 have E:(‖period c τ‖*‖period d τ‖)^2=
   periodPair c d τ^2+((period c τ)*conj (period d τ)).im^2:=by
  rw [←norm_conj (period d τ),←norm_mul,Complex.sq_norm,Complex.normSq_apply]
  unfold periodPair
  ring
 unfold phaseCos
 apply (div_lt_one (mul_pos P Q)).mpr
 by_contra H'
 have A:‖period c τ‖*‖period d τ‖≤periodPair c d τ:=le_of_not_gt H'
 have B:=pow_le_pow_left₀ (mul_nonneg P.le Q.le) A 2
 nlinarith only [B,E,sq_pos_of_ne_zero N]
theorem actual_same_dyon_phase(c:Charge)(τ:ℍ)(h:c.p≠0∨c.q≠0):phaseCos c c τ=1:=by
 have N:‖period c τ‖≠0:=(norm_pos_iff.mpr (period_nonzero c τ h)).ne'
 unfold phaseCos periodPair
 rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,pow_two,div_self (mul_ne_zero N N)]
theorem same_dyon_no_force{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(coupling:g^2=2*π/τ.im)(c:Charge)
 (hc:c.p≠0∨c.q≠0)(x:Positions N)(a b:Fin N)(sep:displacement x a b≠0){X:P3}(Xn:X≠0):
 dyonPotential g τ c c x a b a b X=0:=by
 apply (actual_no_force_iff gp τ coupling c c hc hc x a b a b Xn).mpr
 right
 rw [actual_same_dyon_phase c τ hc,geometryCos,unitD_sq sep]
theorem same_root_nonlocal_attraction{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(coupling:g^2=2*π/τ.im)(c d:Charge)
 (hc:c.p≠0∨c.q≠0)(hd:d.p≠0∨d.q≠0)(H:skew c d≠0)(x:Positions N){a b:Fin N}
 (ne:a≠b)(sep:displacement x a b≠0){X:P3}(Xn:X≠0):
 dyonPotential g τ c d x a b a b X<0:=by
 rw [phase_force gp τ coupling c d hc hd x a b a b Xn,root_squared ne,geometryCos,unitD_sq sep]
 have P:0<‖period c τ‖:=norm_pos_iff.mpr (period_nonzero c τ hc)
 have Q:0<‖period d τ‖:=norm_pos_iff.mpr (period_nonzero d τ hd)
 have R:0<‖X‖:=norm_pos_iff.mpr Xn
 exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (strict_phase_of_nonlocal c d τ hc hd H))
def phaseDirection(u v:RealSix)(c:Charge)(τ:ℍ):RealSix:=fun i=>
  ((period c τ).re/‖period c τ‖)*u i+((period c τ).im/‖period c τ‖)*v i
lemma actual_plane_dot(u v:RealSix)(A B C D:ℝ)(uu:dot u u=1)(vv:dot v v=1)(uv:dot u v=0):
 dot (fun i=>A*u i+B*v i) (fun i=>C*u i+D*v i)=A*C+B*D:=by
 have vu:dot v u=0:=by
  rw [←uv]
  unfold dot
  apply sum_congr rfl;intro i _;ring
 unfold dot at *
 have E(i:Fin 6):(A*u i+B*v i)*(C*u i+D*v i)=
   (A*C)*(u i*u i)+(A*D)*(u i*v i)+(B*C)*(v i*u i)+(B*D)*(v i*v i):=by ring
 simp_rw [E,sum_add_distrib,←mul_sum]
 rw [uu,vv,uv,vu]
 ring
theorem actual_phase_plane(u v:RealSix)(uu:dot u u=1)(vv:dot v v=1)(uv:dot u v=0)
 (c d:Charge)(τ:ℍ):
 dot (phaseDirection u v c τ) (phaseDirection u v d τ)=phaseCos c d τ:=by
 unfold phaseDirection phaseCos periodPair
 rw [actual_plane_dot u v _ _ _ _ uu vv uv]
 simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
 ring
theorem calibrated_geometric_no_force{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(coupling:g^2=2*π/τ.im)(c d:Charge)
 (hc:c.p≠0∨c.q≠0)(hd:d.p≠0∨d.q≠0)(x:Positions N)(a b e f:Fin N)
 (u v:RealSix)(uu:dot u u=1)(vv:dot v v=1)(uv:dot u v=0)
 (A:unitD (displacement x a b)=phaseDirection u v c τ)
 (B:unitD (displacement x e f)=phaseDirection u v d τ)
 {X:P3}(Xn:X≠0):
 dyonPotential g τ c d x a b e f X=0:=by
 apply (actual_no_force_iff gp τ coupling c d hc hd x a b e f Xn).mpr
 right
 rw [geometryCos,A,B,actual_phase_plane u v uu vv uv]
#print axioms strict_phase_of_nonlocal
#print axioms same_root_nonlocal_attraction
#print axioms calibrated_geometric_no_force
end AdS5CFT4.Moduli.DyonStatic

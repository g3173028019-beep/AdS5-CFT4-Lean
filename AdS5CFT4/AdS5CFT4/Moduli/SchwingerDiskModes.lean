import AdS5CFT4.Moduli.SchwingerDiskAction
/-! Radial negative mode of the actual circular instanton and the
near-critical vanishing of its exponent. The fixed-radius shape
calibration establishes a different (positive) variational direction;
no quantum determinant or arbitrary-boundary fluctuation spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerDisk
open Real Filter Set
open scoped Topology
def uj(z R:ℝ):ℝ:=R/(z*sqrt (R^2+z^2))
theorem true_u_jet {z:ℝ}(zp:0<z)(R:ℝ):
    HasDerivAt (uRadius z) (uj z R) R:=by
  have e:(uRadius z)=fun r=>calibration r z:=by
    funext r;exact (geom_u zp r).symm
  rw [e]
  apply (actual_cal_jet (Z:=fun _:ℝ=>z) (r:=R) zp (hasDerivAt_const R z)).congr_deriv
  unfold calD uj;ring
theorem true_radius_negative_mode {T L z E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)
    (ep:0<E)(sub:E<critical T L z):
    let R:=starRadius T L z E
    deriv (diskAction T L z E) R=0 ∧
    HasDerivAt (deriv (diskAction T L z E)) (-2*π*E*z^2*(uj z R)^2) R ∧
    -2*π*E*z^2*(uj z R)^2<0:=by
  dsimp only
  let R:=starRadius T L z E
  have hs:=actual_star_u tp lp zp ep sub
  have hp:0<R:=hs.1
  have root:uRadius z R=starU T L z E:=hs.2
  have e:diskAction T L z E=fun r=>instanton T L z E-π*E*z^2*(uRadius z r-starU T L z E)^2:=by
    funext r;rw [action_measured zp,square_action zp ep]
  have j(r:ℝ):HasDerivAt (diskAction T L z E)
      (-2*π*E*z^2*(uRadius z r-starU T L z E)*uj z r) r:=by
    rw [e]
    apply ((hasDerivAt_const r (instanton T L z E)).sub
      ((((true_u_jet zp r).sub_const (starU T L z E)).pow 2).const_mul (π*E*z^2))).congr_deriv
    ring
  have eq:deriv (diskAction T L z E)=fun r=> -2*π*E*z^2*(uRadius z r-starU T L z E)*uj z r:=by
    funext r;exact (j r).deriv
  have sqp:0<R^2+z^2:=by positivity
  have dj: DifferentiableAt ℝ (uj z) R:=by
    unfold uj
    exact ((hasDerivAt_id R).div
      ((((hasDerivAt_pow 2 R).add_const (z^2)).sqrt sqp.ne').const_mul z)
      (mul_ne_zero zp.ne' (sqrt_pos.mpr sqp).ne')).differentiableAt
  constructor
  · rw [(j R).deriv,root,sub_self];ring
  constructor
  · rw [eq]
    apply ((((true_u_jet zp R).sub_const (starU T L z E)).const_mul (-2*π*E*z^2)).mul dj.hasDerivAt).congr_deriv
    rw [root,sub_self]
    ring
  · have pos:0<uj z R:=by unfold uj;positivity
    nlinarith [mul_pos (mul_pos (mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) pi_pos) ep) (sq_pos_of_pos zp)) (sq_pos_of_pos pos)]
theorem radius_unique {T L z E R:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)(ep:0<E)
    (sub:E<critical T L z)(rp:0≤R)
    (maximal:diskAction T L z E R=instanton T L z E):
    R=starRadius T L z E:=by
  have e:=actual_star_u tp lp zp ep sub
  rw [action_measured zp,square_action zp ep] at maximal
  have a:0<π*E*z^2:=by positivity
  have zero:(uRadius z R-starU T L z E)^2=0:=by
    rcases mul_eq_zero.mp (show π*E*z^2*(uRadius z R-starU T L z E)^2=0 by linarith) with h|h
    · exact False.elim (a.ne' h)
    · exact h
  have eq:uRadius z R=uRadius z (starRadius T L z E):=by
    rw [e.2]
    nlinarith [zero]
  have h:=congrArg (fun u:ℝ=>u^2) eq
  change uRadius z R^2=uRadius z (starRadius T L z E)^2 at h
  unfold uRadius at h
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)] at h
  have h2:R^2=(starRadius T L z E)^2:=by
    field_simp [zp.ne'] at h
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h|h
  · exact h
  · exfalso;linarith [e.1]
def criticalRatio(T L z E:ℝ):ℝ:=E/critical T L z
theorem exact_near_threshold {T L z E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)(ep:0<E):
    instanton T L z E=π*T*L^2*(1-criticalRatio T L z E)^2/criticalRatio T L z E:=by
  unfold instanton Wmass criticalRatio critical
  field_simp [tp.ne',lp.ne',zp.ne',ep.ne'] <;>ring
theorem strict_subcritical_exponent {T L z E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z)(ep:0<E)
    (sub:E<critical T L z): 0 < instanton T L z E:=by
  rw [exact_near_threshold tp lp zp ep]
  have cp:0<critical T L z:=by unfold critical;positivity
  have ratio:0<criticalRatio T L z E:=div_pos ep cp
  have lt:criticalRatio T L z E<1:=(div_lt_iff₀ cp).mpr (by simpa using sub)
  positivity [sq_pos_of_pos (sub_pos.mpr lt)]
#print axioms true_radius_negative_mode
#print axioms radius_unique
#print axioms exact_near_threshold
#print axioms strict_subcritical_exponent
end AdS5CFT4.Moduli.SchwingerDisk

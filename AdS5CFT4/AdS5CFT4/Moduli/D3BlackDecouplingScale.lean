import AdS5CFT4.Moduli.D3FullBlackComplete
import AdS5CFT4.Moduli.D3FullBlackHorizon
/-! Genuine nonextremal decoupling trajectory with α′=a→0⁺,
fixed lam and u_h=h/a. Solve C(C+h⁴)=L⁸ exactly at each
positive a with L⁴=lam a², not by replacing the full asymptotic
harmonic coefficient with its throat value at finite a. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter
open scoped Topology
def reducedC(lam uH a:ℝ):ℝ:=
    2*lam^2/(sqrt (a^4*uH^8+4*lam^2)+a^2*uH^4)
def physicalC(lam uH a:ℝ):ℝ:=a^2*reducedC lam uH a
def physicalL(lam a:ℝ):ℝ:=sqrt (a*sqrt lam)
def physicalH(uH a:ℝ):ℝ:=a*uH
def warpRadius(lam uH u a:ℝ):ℝ:=sqrt (a^2*u^4+reducedC lam uH a)
theorem reducedC_pos {lam:ℝ}(lp:0<lam)(uH a:ℝ):0<reducedC lam uH a:=by
  unfold reducedC;positivity
theorem C0 {lam:ℝ}(lp:0<lam)(uH:ℝ):reducedC lam uH 0=lam:=by
  unfold reducedC
  norm_num
  rw [sqrt_sq lp.le]
  field_simp [lp.ne'] <;>ring
theorem reducedC_cont {lam:ℝ}(lp:0<lam)(uH:ℝ):Continuous (reducedC lam uH):=by
  unfold reducedC
  have F:Continuous (fun a:ℝ=>a^4*uH^8+4*lam^2):=((continuous_id.pow 4).mul continuous_const).add continuous_const
  have J:Continuous (fun a:ℝ=>sqrt (a^4*uH^8+4*lam^2)+a^2*uH^4):=F.sqrt.add ((continuous_id.pow 2).mul continuous_const)
  exact continuous_const.div J (fun a=>show sqrt (a^4*uH^8+4*lam^2)+a^2*uH^4≠0 by positivity)
theorem scaled_charge_constraint {lam:ℝ}(lp:0<lam)(uH a:ℝ):
    reducedC lam uH a*(reducedC lam uH a+a^2*uH^4)=lam^2:=by
  unfold reducedC
  let X:=a^2*uH^4
  have x0:0≤X:=by dsimp [X];positivity
  have e:a^4*uH^8=X^2:=by dsimp [X];ring
  rw [e]
  change (2*lam^2/(sqrt (X^2+4*lam^2)+X))*(2*lam^2/(sqrt (X^2+4*lam^2)+X)+X)=lam^2
  have q:0<sqrt (X^2+4*lam^2)+X:=by positivity
  have S:=sq_sqrt (show 0≤X^2+4*lam^2 by positivity)
  have cform:2*lam^2/(sqrt (X^2+4*lam^2)+X)=(sqrt (X^2+4*lam^2)-X)/2:=by
    apply (div_eq_iff q.ne').mpr
    calc _=(sqrt (X^2+4*lam^2)^2-X^2)/2:=by rw [S];ring
      _=_:=by ring
  rw [cform]
  calc _=(sqrt (X^2+4*lam^2)^2-X^2)/4:=by ring
    _=_:=by rw [S];ring
theorem actual_flux_length_pow {lam a:ℝ}(lp:0<lam)(ap:0<a):
    (physicalL lam a)^4=lam*a^2:=by
  unfold physicalL
  rw [show (sqrt (a*sqrt lam))^4=((sqrt (a*sqrt lam))^2)^2 by ring,sq_sqrt (by positivity),
    mul_pow,sq_sqrt lp.le]
  ring
theorem actual_original_charge {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH:ℝ):
    (physicalL lam a)^8=physicalC lam uH a*(physicalC lam uH a+(physicalH uH a)^4):=by
  rw [show (physicalL lam a)^8=((physicalL lam a)^4)^2 by ring,actual_flux_length_pow lp ap]
  unfold physicalC physicalH
  have e:=scaled_charge_constraint lp uH a
  linear_combination -(a^4)*e
theorem physicalC_pos {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH:ℝ):0<physicalC lam uH a:=by
  unfold physicalC;positivity [reducedC_pos lp uH a]
theorem actual_scaled_warp {lam u a:ℝ}(lp:0<lam)(up:0<u)(ap:0<a)(uH:ℝ):
    sqrt (H (physicalC lam uH a) (a*u))=warpRadius lam uH u a/(a*u^2):=by
  apply (sqrt_eq_iff_eq_sq (by unfold H;positivity [physicalC_pos lp ap uH]) (by unfold warpRadius;positivity [reducedC_pos lp uH a])).mpr
  unfold warpRadius H physicalC
  rw [div_pow,sq_sqrt (by positivity [reducedC_pos lp uH a])]
  field_simp [up.ne',ap.ne'] <;>ring
theorem actual_scaled_blackening {a u:ℝ}(ap:0<a)(up:0<u)(uH:ℝ):
    blackf ((physicalH uH a)^4) (a*u)=blackf (uH^4) u:=by
  unfold blackf physicalH
  field_simp [up.ne',ap.ne'] <;>ring
theorem radius_cont {lam:ℝ}(lp:0<lam)(uH u:ℝ):Continuous (warpRadius lam uH u):=by
  unfold warpRadius
  exact (((continuous_id.pow 2).mul continuous_const).add (reducedC_cont lp uH)).sqrt
theorem radius_pos {lam:ℝ}(lp:0<lam)(uH u a:ℝ):0<warpRadius lam uH u a:=by
  unfold warpRadius;positivity [reducedC_pos lp uH a]
theorem radius_zero {lam:ℝ}(lp:0<lam)(uH u:ℝ):warpRadius lam uH u 0=sqrt lam:=by
  simp [warpRadius,C0 lp uH]
theorem actual_quantized_trajectory {gs a:ℝ}(gp:0<gs)(ap:0<a)(N:ℕ)(Np:0<N){r:ℝ}(rp:0<r):
    magneticFiveFlux gs 1 ((physicalL (4*π*gs*N) a)^4) r=(2*π)^4*a^2*N:=by
  have lp:0<4*π*gs*(N:ℝ):=by positivity
  apply (quantized_flux_iff_charge gp rp 1 _ N).mpr
  rw [actual_flux_length_pow lp ap]
theorem original_exact_solution_along_scale {lam uH u a:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u)(ap:0<a):
    ∀i j:VolumeWarp.Ix,
      VolumeWarp.BlackDiag.actualMixedAll
        (directWarp (physicalL lam a) (physicalC lam uH a) ((physicalH uH a)^4))
        (VolumeWarp.innerWarp (physicalL lam a) (U (physicalL lam a) (physicalC lam uH a))) (a*u) i j=
      fullRRmixed (physicalL lam a) (U (physicalL lam a) (physicalC lam uH a) (a*u)) i j:=by
  exact (original_all_IIB_Einstein
    (by unfold physicalL;positivity) (physicalC_pos lp ap uH)
    (by unfold physicalH;positivity) (by unfold physicalH;exact mul_lt_mul_of_pos_left hu ap)).mpr
    (actual_original_charge lp ap uH)
#print axioms actual_original_charge
#print axioms actual_scaled_warp
#print axioms actual_quantized_trajectory
#print axioms original_exact_solution_along_scale
end AdS5CFT4.Moduli.FullBlackD3.Decoupling

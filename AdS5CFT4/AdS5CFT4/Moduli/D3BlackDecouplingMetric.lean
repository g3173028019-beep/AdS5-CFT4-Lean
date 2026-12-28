import AdS5CFT4.Moduli.D3BlackDecouplingScale
import AdS5CFT4.Moduli.D3FullBlackArea
/-! Actual pullback of the full asymptotically flat metric
under r=α′u in string units ds²/α′. The time and boundary
coordinates are kept fixed (unlike a fixed-L throat blowup).
Pointwise convergence holds for every arbitrary pair of
tangents in the fixed open exterior u>u_h. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter Set
open scoped Topology BigOperators
def originalScaledPair(lam uH u a:ℝ)(v w:FourTangent)(du dw:ℝ)(p q:D3Transverse):ℝ:=
    ((sqrt (H (physicalC lam uH a) (a*u)))⁻¹*blackMink (blackf ((physicalH uH a)^4) (a*u)) v w+
      sqrt (H (physicalC lam uH a) (a*u))*
        ((a*du)*(a*dw)/blackf ((physicalH uH a)^4) (a*u)+(a*u)^2*inner ℝ p q))/a
def regularScaledPair(lam uH u a:ℝ)(v w:FourTangent)(du dw:ℝ)(p q:D3Transverse):ℝ:=
    u^2/(warpRadius lam uH u a)*blackMink (blackf (uH^4) u) v w+
      warpRadius lam uH u a/u^2*(du*dw/blackf (uH^4) u)+
      warpRadius lam uH u a*inner ℝ p q
def throatBlackPair(lam uH u:ℝ)(v w:FourTangent)(du dw:ℝ)(p q:D3Transverse):ℝ:=
    u^2/sqrt lam*blackMink (blackf (uH^4) u) v w+
      sqrt lam/u^2*(du*dw/blackf (uH^4) u)+sqrt lam*inner ℝ p q
theorem actual_radial_pullback(a u:ℝ):HasDerivAt (fun z=>a*z) a u:=by
  simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul a
theorem true_scaled_metric {lam uH u a:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u)(ap:0<a)
    (v w:FourTangent)(du dw:ℝ)(p q:D3Transverse):
    originalScaledPair lam uH u a v w du dw p q=regularScaledPair lam uH u a v w du dw p q:=by
  have up:=hp.trans hu
  unfold originalScaledPair regularScaledPair
  rw [actual_scaled_warp lp up ap uH,actual_scaled_blackening ap up]
  field_simp [ap.ne',up.ne',(radius_pos lp uH u a).ne',
    (blackf_pos up (exterior_power hp hu)).ne'] <;>ring
theorem true_metric_decoupling_limit {lam uH u:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u)
    (v w:FourTangent)(du dw:ℝ)(p q:D3Transverse):
    Tendsto (fun a=>originalScaledPair lam uH u a v w du dw p q) (𝓝[>] 0)
      (𝓝 (throatBlackPair lam uH u v w du dw p q)):=by
  have R:=radius_cont lp uH u
  have I:Continuous (fun a=>u^2/warpRadius lam uH u a):=
    continuous_const.div R (fun a=>(radius_pos lp uH u a).ne')
  have E:Continuous (fun a=>regularScaledPair lam uH u a v w du dw p q):=by
    unfold regularScaledPair
    exact ((I.mul continuous_const).add ((R.div_const (u^2)).mul continuous_const)).add (R.mul continuous_const)
  have T:=E.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
  have e:regularScaledPair lam uH u 0 v w du dw p q=throatBlackPair lam uH u v w du dw p q:=by
    unfold regularScaledPair throatBlackPair
    rw [radius_zero lp uH u]
  change Tendsto _ _ (𝓝 (regularScaledPair lam uH u 0 v w du dw p q)) at T
  rw [e] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with a ap
  exact (true_scaled_metric lp hp hu ap v w du dw p q).symm
theorem actual_temperature_scaled {lam uH a:ℝ}(lp:0<lam)(hp:0<uH)(ap:0<a):
    hawkingT (physicalC lam uH a) (physicalH uH a)=uH/(π*warpRadius lam uH uH a):=by
  unfold hawkingT physicalH
  rw [actual_scaled_warp lp hp ap]
  field_simp [ap.ne',hp.ne',pi_pos.ne',(radius_pos lp uH uH a).ne'] <;>ring
theorem true_temperature_limit {lam uH:ℝ}(lp:0<lam)(hp:0<uH):
    Tendsto (fun a=>hawkingT (physicalC lam uH a) (physicalH uH a)) (𝓝[>] 0)
      (𝓝 (uH/(π*sqrt lam))) :=by
  have U:Continuous (fun a=>uH/(π*warpRadius lam uH uH a)):=
    continuous_const.div (continuous_const.mul (radius_cont lp uH uH)) (fun a=>mul_ne_zero pi_pos.ne' (radius_pos lp uH uH a).ne')
  have V:=U.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
  change Tendsto _ _ (𝓝 (uH/(π*warpRadius lam uH uH 0))) at V
  rw [radius_zero lp uH uH] at V
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with a ap
  exact (actual_temperature_scaled lp hp ap).symm
#print axioms true_scaled_metric
#print axioms true_metric_decoupling_limit
#print axioms true_temperature_limit
end AdS5CFT4.Moduli.FullBlackD3.Decoupling

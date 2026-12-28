import AdS5CFT4.Moduli.D3BlackDecouplingMetric
/-! Identify the actual metric limit with the independently
Einstein-checked ingoing AdS5 black brane (times S5), rather
than naming an algebraic limit without the original physical
target. The static-to-EF tangent shift is evaluated explicitly. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter
open scoped BigOperators Topology
def throatL(lam:ℝ):ℝ:=sqrt (sqrt lam)
def efVector(F:ℝ)(v:FourTangent)(du:ℝ):Black.Ix→ℝ
  | .v=>v 0+du/F
  | .r=>du
  | .x i=>v i.succ
def efPair(L u F:ℝ)(v w:FourTangent)(du dw:ℝ):ℝ:=
    Black.sum5 (fun i=>Black.sum5 (fun j=>Black.metric L u F i j*efVector F v du i*efVector F w dw j))
theorem actual_ef_pair (L u F:ℝ)(v w:FourTangent)(du dw:ℝ):
    efPair L u F v w du dw=
      -F*(v 0+du/F)*(w 0+dw/F)+(v 0+du/F)*dw+du*(w 0+dw/F)+
      u^2/L^2*∑i:Fin 3,v i.succ*w i.succ:=by
  unfold efPair
  norm_num [Black.sum5,Black.metric,efVector,Fin.sum_univ_succ]
  ring
theorem throat_lapse {lam u:ℝ}(lp:0<lam)(up:0<u)(uH:ℝ):
    Black.lapse (throatL lam) uH u=u^2/sqrt lam*blackf (uH^4) u:=by
  unfold Black.lapse throatL blackf
  rw [sq_sqrt (sqrt_nonneg _)]
  field_simp [up.ne',(sqrt_pos.mpr lp).ne'] <;>ring
theorem exact_throat_black_product {lam uH u:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u)
    (v w:FourTangent)(du dw:ℝ)(p q:D3Transverse):
    throatBlackPair lam uH u v w du dw p q=
      efPair (throatL lam) u (Black.lapse (throatL lam) uH u) v w du dw+
      sqrt lam*inner ℝ p q:=by
  have up:=hp.trans hu
  have fp:=blackf_pos up (exterior_power hp hu)
  have Lp:0<sqrt lam:=sqrt_pos.mpr lp
  rw [actual_ef_pair]
  rw [show -Black.lapse (throatL lam) uH u*(v 0+du/Black.lapse (throatL lam) uH u)*
      (w 0+dw/Black.lapse (throatL lam) uH u)+(v 0+du/Black.lapse (throatL lam) uH u)*dw+
      du*(w 0+dw/Black.lapse (throatL lam) uH u)=
      -Black.lapse (throatL lam) uH u*v 0*w 0+du*dw/Black.lapse (throatL lam) uH u from
      Black.static_coordinate_pair (by rw [throat_lapse lp up];positivity) (v 0) du (w 0) dw]
  rw [throat_lapse lp up]
  unfold throatL throatBlackPair blackMink
  rw [sq_sqrt (sqrt_nonneg _)]
  norm_num [Fin.sum_univ_succ]
  field_simp [up.ne',fp.ne',Lp.ne'] <;>ring
theorem exact_decoupling_to_verified_black_product {lam uH u:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u)
    (v w:FourTangent)(du dw:ℝ)(p q:D3Transverse):
    Tendsto (fun a=>originalScaledPair lam uH u a v w du dw p q) (𝓝[>] 0)
      (𝓝 (efPair (throatL lam) u (Black.lapse (throatL lam) uH u) v w du dw+sqrt lam*inner ℝ p q)):=by
  rw [←exact_throat_black_product lp hp hu]
  exact true_metric_decoupling_limit lp hp hu v w du dw p q
theorem temperature_to_verified_black {lam uH:ℝ}(lp:0<lam)(hp:0<uH):
    Tendsto (fun a=>hawkingT (physicalC lam uH a) (physicalH uH a)) (𝓝[>] 0)
      (𝓝 (Black.hawkingT (throatL lam) uH)):=by
  unfold Black.hawkingT throatL
  rw [sq_sqrt (sqrt_nonneg _)]
  exact true_temperature_limit lp hp
#print axioms exact_throat_black_product
#print axioms exact_decoupling_to_verified_black_product
#print axioms temperature_to_verified_black
end AdS5CFT4.Moduli.FullBlackD3.Decoupling

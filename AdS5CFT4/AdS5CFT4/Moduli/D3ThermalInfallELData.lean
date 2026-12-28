import AdS5CFT4.Moduli.D3ThermalInfallAction
/-! On the explicit fall, independently computed EF momentum and proper
clock agree with the same energy level. These are exact local identities
on the closed trajectory including the initial turning point. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set
open scoped Topology

def pathV(T L H R0 τ:ℝ):ℝ:=deriv (fallEFTime T L H R0) τ
def pathR(T L H R0 τ:ℝ):ℝ:=deriv (fallRadius T L H R0) τ
def pathPV(T L H R0 τ:ℝ):ℝ:=efConjV T L H (fallRadius T L H R0 τ) (pathV T L H R0 τ) (pathR T L H R0 τ)
def pathPR(T L H R0 τ:ℝ):ℝ:=efConjR T L H (fallRadius T L H R0 τ) (pathV T L H R0 τ) (pathR T L H R0 τ)
def simplePR(T L H R0 τ:ℝ):ℝ:=areaMass T L (fallRadius T L H R0 τ)^2/
  (releaseE T L H R0+potentialOffset T L H (fallRadius T L H R0 τ)+fallDroot T L H R0 τ)

theorem EF_path_values {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    pathV T L H R0 τ=fallVSpeed T L H R0 τ∧
    pathR T L H R0 τ=-fallDroot T L H R0 τ/areaMass T L (fallRadius T L H R0 τ)∧
    efNorm L H (fallRadius T L H R0 τ) (pathV T L H R0 τ) (pathR T L H R0 τ)=1:=by
  refine ⟨(actual_EF_time_derivative tp lp hp rr τn τh).deriv,?_,?_⟩
  · rw [pathR,(actual_proper_radial_branch tp lp hp rr τn τh).deriv,actual_discriminant_root tp lp hp rr τn τh]
  · have e:clockNorm L H (fallRadius T L H R0 τ) (pathV T L H R0 τ) (pathR T L H R0 τ) = -1:=
      (actual_proper_clock tp lp hp rr τn τh).1
    unfold efNorm clockNorm Black.metric at *
    linarith

theorem EF_discriminant_identity {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    areaMass T L (fallRadius T L H R0 τ)^2*Black.lapse L H (fallRadius T L H R0 τ)=
      (releaseE T L H R0+potentialOffset T L H (fallRadius T L H R0 τ))^2-fallDroot T L H R0 τ^2:=by
  let R:=fallRadius T L H R0 τ
  have lo:H≤R:=(fallRadius_fourth tp lp hp rr τn τh).1
  have ds:fallDroot T L H R0 τ^2=radialDisc T L H R0 R:=by
    rw [←actual_discriminant_root tp lp hp rr τn τh]
    apply sq_sqrt
    rw [exact_discriminant lp hp rr lo]
    exact mul_nonneg (gapSlope_pos tp lp hp rr).le (sub_nonneg.mpr (pow_le_pow_left₀ (hp.trans_le lo).le (fallRadius_fourth tp lp hp rr τn τh).2.1 4))
  rw [←rest_square_lapse lp hp lo,ds]
  unfold radialDisc
  ring

theorem actual_path_momenta {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    pathPV T L H R0 τ= -releaseE T L H R0∧pathPR T L H R0 τ=simplePR T L H R0 τ:=by
  obtain ⟨a,b,c⟩:=EF_path_values tp lp hp rr τn τh
  let R:=fallRadius T L H R0 τ
  let B:=areaMass T L R
  let P:=releaseE T L H R0+potentialOffset T L H R
  let d:=fallDroot T L H R0 τ
  have pp:0<P+d:=EF_denom_pos tp lp hp rr τn τh
  have bp:0<B:=by unfold B areaMass;positivity [hp.trans_le (fallRadius_fourth tp lp hp rr τn τh).1]
  have eq:B^2*Black.lapse L H R=P^2-d^2:=EF_discriminant_identity tp lp hp rr τn τh
  unfold pathPV pathPR efConjV efConjR
  rw [c,sqrt_one,a,b]
  constructor
  · change -B*(Black.lapse L H R*(B/(P+d))-(-d/B))/1+potentialOffset T L H R= -releaseE T L H R0
    have e:B*(Black.lapse L H R*(B/(P+d))-(-d/B))=P:=by
      field_simp [pp.ne',bp.ne']
      linear_combination eq
    rw [neg_mul,div_one,e]
    dsimp [P];ring
  · unfold simplePR fallVSpeed
    ring
#print axioms EF_path_values
#print axioms actual_path_momenta
end AdS5CFT4.Moduli.ThermalProbe

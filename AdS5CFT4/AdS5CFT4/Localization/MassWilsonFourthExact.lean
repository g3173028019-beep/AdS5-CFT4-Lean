import AdS5CFT4.Localization.MassWilsonFourthAverage
import AdS5CFT4.Localization.MassWilsonFourthLog
/-! The fourth mass derivative of the actual normalized positive
mixed observable. The vacuum/contact term is removed only after
taking the two true logarithmic cumulants. -/
noncomputable section
open MeasureTheory Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassAction MassHessian AdS5CFT4.SUSY.SphereFourth

def unitTest(N:ℕ):Test N where
  w:=fun _↦1
  measurable:=measurable_const
  positive:=fun _↦one_pos
  cap:=1
  slope:=0
  bound:=fun _↦by simp
def avg{N:ℕ}(W:Test N)(f:cartan N→ℝ):ℝ:=
  (∫x,W.w x*f x ∂weylMeasure N)/(∫x,W.w x ∂weylMeasure N)
def ownFourth{N:ℕ}(W:Test N)(s:ℝ):ℝ:=
  iteratedDeriv 4 (fun m↦log (weightedZ W s m)) 0

theorem weighted_jet{N:ℕ}(W:Test N)(s:ℝ):
    JetNeighborhood (weightedZ W s) (weightedZ1 W s) (weightedZ₂ W s) (weightedZ₃ W s) (weightedZ₄ W s) 0:=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by constructor <;> norm_num
  unfold JetNeighborhood
  filter_upwards [Ioo_mem_nhds H.1 H.2,(d_weightedZ W s H).continuousAt.eventually_ne (weightedZ_positive0 W s).ne'] with y Y P
  exact ⟨d_weightedZ W s Y,d_weightedZ₁ W s Y,d_weightedZ₂ W s Y,d_weightedZ₃ W s Y,P⟩

theorem own_fourth{N:ℕ}(W:Test N)(s:ℝ):
    ownFourth W s=avg W (fun x↦3*(insert s x)^2+L4 s x 0)-3*(avg W (insert s))^2:=by
  unfold ownFourth
  rw [log_fourth_jet (weightedZ1_zero W s) (weighted_jet W s),
    weightedZ_zero,weighted₂_zero,weighted₄_zero]
  rfl

theorem unitZ(N:ℕ)(s m:ℝ):weightedZ (unitTest N) s m=Z N s m:=by
  simp [weightedZ,unitTest,Z]

def mixedFourth{N:ℕ}(W:Test N)(s:ℝ):ℝ:=iteratedDeriv 4 (fun m↦log (normalized W s m)) 0

theorem mixed_fourth{N:ℕ}(W:Test N)(s:ℝ):mixedFourth W s=ownFourth W s-ownFourth (unitTest N) s:=by
  unfold mixedFourth ownFourth
  have H:=log_ratio_fourth (weighted_jet W s) (weighted_jet (unitTest N) s)
  simpa only [normalized,unitZ] using H

theorem measured_difference{N:ℕ}(W:Test N)(s:ℝ):
    mixedFourth W s=
      (avg W (fun x↦3*(insert s x)^2+L4 s x 0)-3*(avg W (insert s))^2)-
      (avg (unitTest N) (fun x↦3*(insert s x)^2+L4 s x 0)-3*(avg (unitTest N) (insert s))^2):=by
  rw [mixed_fourth,own_fourth,own_fourth]
#print axioms measured_difference
end AdS5CFT4.Localization.MassWilson

import AdS5CFT4.SUSY.PWMMFrame
import AdS5CFT4.Localization.CommutingCylinder
/-! True scaled round cylinder curvature and radius-volume Jacobian.
The right-frame sign and the radius are not absorbed into a fitted
mass: the curvature enters the original conformal coupling R_sc/6. -/
noncomputable section
open Matrix BigOperators MeasureTheory
namespace AdS5CFT4.SUSY.PWMM
open Localization.CommutingCylinder (Ix metric eps bracketC connection ricci scalarCurvature volume3)
open AdS4CFT3.OneLoop.Frame
def bc(R:ℝ)(k i j:Ix):ℝ:=(-1/R)*bracketC k i j
def lc(R:ℝ)(k i j:Ix):ℝ:=(-1/R)*connection k i j
lemma koszul_read(R:ℝ)(k i j:Ix):
 lc R k i j=∑p:Ix,metric k p/2*(∑l:Ix, (-metric i l*bc R l j p+
    metric j l*bc R l p i+metric p l*bc R l i j)):=by
 unfold lc bc connection
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro p _
 rw [show (-1/R)*(metric k p/2* (∑l:Ix,(-metric i l*bracketC l j p+
    metric j l*bracketC l p i+metric p l*bracketC l i j)))=
   metric k p/2*((-1/R)* (∑l:Ix,(-metric i l*bracketC l j p+
    metric j l*bracketC l p i+metric p l*bracketC l i j))) by ring]
 congr 1
 rw [Finset.mul_sum];apply Finset.sum_congr rfl
 intro l _
 ring
theorem actual_lc(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(i j k:Fin 3):
 lc R (some j) (some i) (some k)=Cylinder.spatialInner R (E R j q)
 (tangentProjection q (fderiv ℝ (E R k) q (E R i q))) :=by
 rw [lc,Localization.CommutingCylinder.actual_connection]
 exact (Cylinder.radius_omega R hr false hq i j k).symm
def rc(R:ℝ)(a b:Ix):ℝ:=∑k:Ix,∑l:Ix,(
 lc R k k l*lc R l b a-lc R k b l*lc R l k a-bc R l k b*lc R k l a)
lemma scaled_ricci(R:ℝ)(a b:Ix):rc R a b=(-1/R)^2*ricci a b:=by
 unfold rc ricci lc bc
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k _
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro l _
 ring
def sc(R:ℝ):ℝ:=∑i:Ix,∑j:Ix,metric i j*rc R j i
theorem scalar_curvature(R:ℝ)(h:R≠0):sc R=6/R^2:=by
 unfold sc
 simp_rw [scaled_ricci]
 have M:(∑i:Ix,∑j:Ix,metric i j*((-1/R)^2*ricci j i))=(-1/R)^2*scalarCurvature:=by
  unfold scalarCurvature
  rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro j _
  ring
 rw [M,Localization.CommutingCylinder.actual_scalar_curvature]
 field_simp [h]
def metricScale(R:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=R^2 • 1
lemma scale_det(R:ℝ):(metricScale R).det=R^6:=by
 rw [metricScale,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin];ring
theorem volume_jacobian(R:ℝ)(h:0≤R):Real.sqrt (metricScale R).det=R^3:=by
 rw [scale_det,show R^6=(R^3)^2 by ring,Real.sqrt_sq (by positivity)]
def spatialVolume(R:ℝ):ℝ:=Real.sqrt (metricScale R).det*volume3
theorem actual_volume(R:ℝ)(h:0≤R):spatialVolume R=2*Real.pi^2*R^3:=by
 rw [spatialVolume,volume_jacobian R h,Localization.CommutingCylinder.volume3_eq];ring
#print axioms koszul_read
#print axioms actual_lc
#print axioms scalar_curvature
#print axioms actual_volume
end AdS5CFT4.SUSY.PWMM

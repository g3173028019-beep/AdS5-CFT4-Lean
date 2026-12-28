import AdS5CFT4.Gauge.BitThreadCap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import AdS5CFT4.Gauge.BitThreadContinuity
/-! Finite UV cutoff: the hemisphere ends at the disk
r²=R²−e², not at r=R. The matching lower boundary has
the opposite orientation. The source-free density is
the true coordinate flux; Stokes is a standard geometry input. -/
noncomputable section
namespace AdS5CFT4.Gauge.BitThread
open Real Finset MeasureTheory Set
open scoped BigOperators

def capPoint (R:ℝ)(x:X3):X4:=Fin.cases (capHeight R x) x
def bottomPoint (e:ℝ)(x:X3):X4:=Fin.cases e x
def disk (R e:ℝ):Set X3:={x| (x 0)^2+(x 1)^2+(x 2)^2≤R^2-e^2}
def lowerFlux (L R e:ℝ)(x:X3):ℝ:=dens L R (bottomPoint e x) 0
def capFlux (L R:ℝ)(x:X3):ℝ:=fluxDensity L (capHeight R x) (flow L R (capPoint R x)) (capSlope (capPoint R x))
def capArea (L R:ℝ)(x:X3):ℝ:=areaDensity L (capHeight R x) (capSlope (capPoint R x))

theorem disk_cap_regular {R e:ℝ}(ep:0<e)(x:X3)(hx:x∈disk R e):
    0<capHeight R x ∧ r2 (capPoint R x)+(capPoint R x 0)^2=R^2:=by
  have h:0<R^2-(x 0)^2-(x 1)^2-(x 2)^2:=by
    change (x 0)^2+(x 1)^2+(x 2)^2≤R^2-e^2 at hx
    nlinarith [sq_pos_of_pos ep]
  refine ⟨sqrt_pos_of_pos h,?_⟩
  change (x 0)^2+(x 1)^2+(x 2)^2+(sqrt (R^2-(x 0)^2-(x 1)^2-(x 2)^2))^2=R^2
  rw [sq_sqrt h.le]
  ring

theorem cutoff_pointwise_calibration {L R e:ℝ}(Lp:0<L)(Rp:0<R)(ep:0<e)
    (x:X3)(hx:x∈disk R e):capFlux L R x=capArea L R x:=by
  have H:=disk_cap_regular ep x hx
  exact calibrated_cap Lp Rp (capPoint R x) H.1 H.2

theorem lower_flux_density {L R e:ℝ}(Lp:0<L)(Rp:0<R)(ep:0<e)(x:X3):
    lowerFlux L R e x =
    8*L^3*R^3*(R^2+e^2-r2 (bottomPoint e x))/
      (((r2 (bottomPoint e x)+e^2-R^2)^2+4*R^2*e^2)^2):=by
  have H:1+(u R (bottomPoint e x))^2≠0:=by positivity
  have H':(r2 (bottomPoint e x)+e^2-R^2)^2+4*R^2*e^2≠0:=by positivity
  unfold lowerFlux dens u1
  norm_num [bottomPoint,u,r2] at *
  field_simp [Rp.ne',ep.ne',H,H'] <;>ring

/- Ordinary divergence theorem on the region e≤z≤capHeight R x,
x∈disk R e, expressed in coordinate measure. The top has directed
normal covector (1,−∂cap), the bottom −dz, and their common edge
has codimension two, hence no third wall term. An independently
provided theorem for arbitrary smooth coordinate density J is an
explicit mathematical input (not the calibrated equality itself). -/
def GaussCap (R e:ℝ):Prop:=∀ J:X4→X4,∀ D:X4→X4,
    (∀ X:X4,0<X 0→ContinuousAt J X ∧ ContinuousAt D X) →
    (∀ X:X4, e≤X 0 → X 0≤capHeight R (fun i=>X i.succ) →
      (fun i=>X i.succ)∈disk R e → ∀ i:Ix,
      HasDerivAt (fun s=>J (Function.update X i s) i) (D X i) (X i)) →
    (∀ X:X4, e≤X 0 → X 0≤capHeight R (fun i=>X i.succ) →
      (fun i=>X i.succ)∈disk R e → (∑i:Ix,D X i)=0) →
    (∫x in disk R e,∑i:Ix,J (capPoint R x) i*normalGraph (capSlope (capPoint R x)) i)=
    (∫x in disk R e,J (bottomPoint e x) 0)

theorem regulated_ball_calibration {L R e:ℝ}(Lp:0<L)(Rp:0<R)(ep:0<e)(G:GaussCap R e):
    (∫x in disk R e,capArea L R x)=(∫x in disk R e,lowerFlux L R e x):=by
  have J:=G (dens L R) (dDens L R)
    (fun X zp=>continuous_density Rp L X zp)
    (fun X a _ _ i=>actual_density_jet Rp X (ep.trans_le a) i)
    (fun X a _ _=>actual_zero_divergence Lp Rp X (ep.trans_le a))
  have C:Continuous (fun x:X3=>(x 0)^2+(x 1)^2+(x 2)^2):=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2)
  have D:MeasurableSet (disk R e):=(isClosed_le C continuous_const).measurableSet
  unfold lowerFlux
  rw [←J]
  apply setIntegral_congr_fun D
  intro x hx
  rw [←cutoff_pointwise_calibration Lp Rp ep x hx]
  unfold capFlux fluxDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←mul_assoc]
  change volume L (capPoint R x 0)*flow L R (capPoint R x) i*normalGraph (capSlope (capPoint R x)) i=_
  rw [density_metric Lp (capPoint R x) (disk_cap_regular ep x hx).1]

#print axioms lower_flux_density
#print axioms regulated_ball_calibration
end AdS5CFT4.Gauge.BitThread

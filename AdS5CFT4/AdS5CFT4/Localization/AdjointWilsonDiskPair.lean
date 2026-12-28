import AdS5CFT4.Localization.AdjointWilsonPlanar
import AdS5CFT4.Localization.WilsonDisk
/-! # Two orientation-reversed disconnected classical F1 disks
At vanishing two-form background the Nambu–Goto density and the
proper boundary-length subtraction do not depend on reversal of
the angular orientation. Compute this from the actual induced
tangents, not from the planar matrix factorization. Their independent
regulated actions add; the ordered planar strong-coupling adjoint
matrix limit has the matching exponential, with independent squared
Bessel prefactor. No annulus stability or quantum interaction between
coincident disks is inferred.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AdjointWilsonDiskPair
open WilsonDisk

def reversedBody(R z t:ℝ):Point:=body R z (-t)
def reversedRadial(R z t:ℝ):Point:=tangentZ R z (-t)
def reversedAngular(R z t:ℝ):Point:= -tangentAngle R z (-t)

theorem reversed_radial {R z:ℝ}(Z:z∈Ioo (0:ℝ) R)(t:ℝ)(i:Fin 5):
    HasDerivAt (fun s ↦reversedBody R s t i) (reversedRadial R z t i) z:=radial_tangent Z (-t) i

theorem reversed_angular(R z t:ℝ)(i:Fin 5):
    HasDerivAt (fun s ↦reversedBody R z s i) (reversedAngular R z t i) t:=by
  have H:HasDerivAt (fun s:ℝ ↦ -s) (-1) t:=(hasDerivAt_id' t).neg
  have A:=(angle_tangent R z (-t) i).comp t H
  simpa [reversedBody,reversedAngular,Function.comp_def] using A

theorem metric_neg(p u v:Point):metric p u (-v)= -metric p u v:=by
  unfold metric
  simp [Finset.sum_neg_distrib,neg_div]

theorem metric_neg_both(p u:Point):metric p (-u) (-u)=metric p u u:=by
  unfold metric
  simp

theorem reversed_density(R z t:ℝ):
    areaElement (reversedBody R z t) (reversedRadial R z t) (reversedAngular R z t)=
      areaElement (body R z t) (tangentZ R z t) (tangentAngle R z t):=by
  unfold reversedBody reversedRadial reversedAngular
  have H:areaElement (body R z (-t)) (tangentZ R z (-t)) (-tangentAngle R z (-t))=
      areaElement (body R z (-t)) (tangentZ R z (-t)) (tangentAngle R z (-t)):=by
    unfold areaElement
    rw [metric_neg_both,metric_neg,neg_sq]
  rw [H,induced_density,induced_density]

def reversedArea(R eps:ℝ):ℝ:=
  ∫z in eps..R,∫t in (0:ℝ)..2*π,
    areaElement (reversedBody R z t) (reversedRadial R z t) (reversedAngular R z t)
def reversedBoundary(R eps:ℝ):ℝ:=
  ∫t in (0:ℝ)..2*π,sqrt (metric (reversedBody R eps t) (reversedAngular R eps t) (reversedAngular R eps t))

theorem exact_area(R eps:ℝ):reversedArea R eps=cutoffArea R eps:=by
  unfold reversedArea cutoffArea
  simp_rw [reversed_density]

theorem exact_boundary(R eps:ℝ):reversedBoundary R eps=properPerimeter R eps:=by
  unfold reversedBoundary properPerimeter reversedBody reversedAngular
  simp only [metric_neg_both,body,tangentAngle,tangent_dot,mul_zero,mul_one,add_zero,zero_add]

def renPair(R eps:ℝ):ℝ:=renArea R eps+reversedArea R eps-reversedBoundary R eps

theorem pair_area_limit {R:ℝ}(R0:0<R):
    Tendsto (renPair R) (𝓝[>] (0:ℝ)) (𝓝 (-4*π)):=by
  have H:renPair R=fun eps ↦2*renArea R eps:=by
    funext eps
    rw [renPair,exact_area,exact_boundary]
    unfold renArea
    ring
  rw [H]
  have T:=(renArea_limit R0).const_mul 2
  rw [show 2*(-2*π)= -4*π by ring] at T
  exact T

def classical(ell a R eps:ℝ):ℝ:=exp (-(ell^2/(2*π*a))*renPair R eps)
theorem pair_classical {ell a lam R:ℝ}(R0:0<R)(K:ell^2/a=sqrt lam):
    Tendsto (classical ell a R) (𝓝[>] (0:ℝ)) (𝓝 (exp (2*sqrt lam))):=by
  have H:=((pair_area_limit R0).const_mul (-(ell^2/(2*π*a)))).rexp
  have E: -(ell^2/(2*π*a))*(-4*π)=2*sqrt lam:=by
    rw [←K]
    field_simp [pi_ne_zero] <;>ring
  unfold classical
  simpa only [E] using H

def planar(lam:ℝ):ℝ:=(besselRatio (lam/4))^2
theorem planar_strong:
    Tendsto (fun lam:ℝ ↦lam^(3/2:ℝ)*exp (-2*sqrt lam)*planar lam) atTop (𝓝 (2/π)):=by
  have H:=planar_strong_coupling.pow 2
  rw [sq_sqrt (by positivity :0≤2/π)] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with lam L
  unfold planar
  have A:(lam^(3/4:ℝ))^2=lam^(3/2:ℝ):=by rw [←rpow_mul_natCast L];norm_num
  have B:(exp (-sqrt lam))^2=exp (-2*sqrt lam):=by rw [pow_two,←exp_add];congr 1;ring
  rw [mul_pow,mul_pow,A,B]

#print axioms pair_classical
#print axioms planar_strong
end AdS5CFT4.Localization.AdjointWilsonDiskPair

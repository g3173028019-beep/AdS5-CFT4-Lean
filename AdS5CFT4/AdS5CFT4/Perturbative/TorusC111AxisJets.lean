import AdS5CFT4.Perturbative.TorusC111LocalCoeff
import AdS5CFT4.Perturbative.TorusC111PairGraph
/-! Unified genuine coordinate-axis jets and uniform majorant on
a common open interval for all nonzero labels. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Complex Set
open scoped UpperHalfPlane

def axisX(a:Bool)(z:ℍ)(t:ℝ):ℝ:=if a then z.re else t
def axisY(a:Bool)(z:ℍ)(t:ℝ):ℝ:=if a then t else z.im
def axisCenter(a:Bool)(z:ℍ):ℝ:=if a then z.im else z.re

def axisDomain(a:Bool)(z:ℍ):Set ℝ:=
  Ioo (axisCenter a z-z.im/2) (axisCenter a z+z.im/2)

theorem axis_center_mem(a:Bool)(z:ℍ):axisCenter a z∈axisDomain a z:=by
  unfold axisDomain
  exact ⟨by linarith [z.im_pos],by linarith [z.im_pos]⟩

theorem axisDomain_valid(a:Bool)(z:ℍ)(t:ℝ)(ht:t∈axisDomain a z)(k:Labels):
    realD (k 0) (k 1) z.re z.im≤4*realD (k 0) (k 1) (axisX a z t) (axisY a z t)∧
      z.im/2≤axisY a z t∧axisY a z t≤3*z.im/2:=by
  cases a
  · exact ⟨realD_x_local _ _ _ _ _ z.im_pos ht,by change z.im/2≤z.im;linarith [z.im_pos],
      by change z.im≤3*z.im/2;linarith [z.im_pos]⟩
  · change t∈Ioo (z.im-z.im/2) (z.im+z.im/2) at ht
    have V:t∈Ioo (z.im/2) (3*z.im/2):=⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨realD_y_local _ _ _ _ _ z.im_pos V,V.1.le,V.2.le⟩

theorem axis_realD_pos(a:Bool)(z:ℍ)(t:ℝ)(ht:t∈axisDomain a z)(k:Labels)(hk:k≠0):
    0<realD (k 0) (k 1) (axisX a z t) (axisY a z t):=by
  have P:0<realD (k 0) (k 1) z.re z.im:=lt_of_le_of_ne
    (by unfold realD;positivity) (Ne.symm (realD_ne z k hk))
  linarith [(axisDomain_valid a z t ht k).1]

def axisCoeff0(a:Bool)(z:ℍ)(k:Labels)(t:ℝ):ℝ:=
  labelCoeff k (axisX a z t) (axisY a z t)
def axisCoeff1(a:Bool)(z:ℍ)(k:Labels)(t:ℝ):ℝ:=
  if a then labelCoeffY k z.re t else labelCoeffX k t z.im
def axisCoeff2(a:Bool)(z:ℍ)(k:Labels)(t:ℝ):ℝ:=
  if a then coeffYY (k 0) (k 1) z.re t else coeffXX (k 0) (k 1) t z.im

theorem axisCoeff0_jet(a:Bool)(z:ℍ)(k:Labels)(hk:k≠0)(t:ℝ)(ht:t∈axisDomain a z):
    HasDerivAt (axisCoeff0 a z k) (axisCoeff1 a z k t) t:=by
  have H:=(axis_realD_pos a z t ht k hk).ne'
  cases a
  · exact coeff_dx (k 0) (k 1) t z.im H
  · exact coeff_dy (k 0) (k 1) z.re t H

theorem axisCoeff1_jet(a:Bool)(z:ℍ)(k:Labels)(hk:k≠0)(t:ℝ)(ht:t∈axisDomain a z):
    HasDerivAt (axisCoeff1 a z k) (axisCoeff2 a z k t) t:=by
  have H:=(axis_realD_pos a z t ht k hk).ne'
  cases a
  · exact coeffX_dx (k 0) (k 1) t z.im H
  · exact coeffY_dy (k 0) (k 1) z.re t H

def coeffMajor(z:ℍ)(k:Labels):ℝ:=localCoeffSize z.im*realGreenCoeff z k

theorem coeffMajor_nonneg(z:ℍ)(k:Labels):0≤coeffMajor z k:=
  mul_nonneg (localCoeffSize_nonneg _ z.im_pos) (realGreenCoeff_nonneg z k)

theorem axisCoeff_bounds(a:Bool)(z:ℍ)(k:Labels)(hk:k≠0)(t:ℝ)(ht:t∈axisDomain a z):
    |axisCoeff0 a z k t|≤coeffMajor z k∧|axisCoeff1 a z k t|≤coeffMajor z k∧
      |axisCoeff2 a z k t|≤coeffMajor z k:=by
  have P:0<realD (k 0) (k 1) z.re z.im:=lt_of_le_of_ne
    (by unfold realD;positivity) (Ne.symm (realD_ne z k hk))
  have V:=axisDomain_valid a z t ht k
  have H:=all_coeff_local_bound (k 0) (k 1) z.re z.im
    (axisX a z t) (axisY a z t) z.im_pos P V.1 V.2.1 V.2.2
  have G:coeffXY (k 0) (k 1) z.re z.im=realGreenCoeff z k:=label_coeff_eq z k
  rw [G] at H
  cases a
  · exact ⟨H.1,H.2.1,H.2.2.2.1⟩
  · exact ⟨H.1,H.2.2.1,H.2.2.2.2⟩

#print axioms axisCoeff0_jet
#print axioms axisCoeff1_jet
#print axioms axisCoeff_bounds
end AdS5CFT4.Perturbative.Torus

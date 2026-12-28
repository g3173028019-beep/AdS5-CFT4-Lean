import AdS5CFT4.Gauge.BitThreadBallFlow
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
/-! Actual coordinate density and diagonal partial derivatives continuous
throughout the open physical patch z>0. -/
noncomputable section
namespace AdS5CFT4.Gauge.BitThread
open Real

theorem continuous_u_data {R:ℝ}(Rp:0<R)(X:X4)(zp:0<X 0):
    ContinuousAt (u R) X ∧ (∀i:Ix,ContinuousAt (fun Y:X4=>u1 R Y i) X) ∧
      (∀i:Ix,ContinuousAt (fun Y:X4=>u2 R Y i) X):=by
  have Z (i:Ix):ContinuousAt (fun Y:X4=>Y i) X:=continuousAt_apply i X
  have Q:ContinuousAt r2 X:=((Z 1).pow 2 |>.add ((Z 2).pow 2)).add ((Z 3).pow 2)
  have uC:ContinuousAt (u R) X:=
    ((Q.add ((Z 0).pow 2)).sub (continuousAt_const (y:=R^2))).div
      ((Z 0).const_mul (2*R)) (mul_ne_zero (by positivity) zp.ne')
  refine ⟨uC,?_,?_⟩
  · intro i
    by_cases h:i=0
    · simp only [u1,h,ite_true]
      exact ((((Z 0).pow 2).sub Q).add (continuousAt_const (y:=R^2))).div
        (((Z 0).pow 2).const_mul (2*R)) (by positivity)
    · simp only [u1,h,ite_false]
      exact (Z i).div ((Z 0).const_mul R) (mul_ne_zero Rp.ne' zp.ne')
  · intro i
    by_cases h:i=0
    · simp only [u2,h,ite_true]
      exact (Q.sub (continuousAt_const (y:=R^2))).div (((Z 0).pow 3).const_mul R) (by positivity)
    · simp only [u2,h,ite_false]
      exact continuousAt_const.div ((Z 0).const_mul R) (mul_ne_zero Rp.ne' zp.ne')

theorem continuous_density {R:ℝ}(Rp:0<R)(L:ℝ)(X:X4)(zp:0<X 0):
    ContinuousAt (dens L R) X ∧ ContinuousAt (dDens L R) X:=by
  obtain ⟨U,A,B⟩:=continuous_u_data Rp X zp
  have Z:ContinuousAt (fun Y:X4=>Y 0) X:=continuousAt_apply 0 X
  have H2:ContinuousAt (fun Y:X4=>(1+u R Y^2)^2) X:=
    ((continuousAt_const (y:=1)).add (U.pow 2)).pow 2
  have H3:ContinuousAt (fun Y:X4=>(1+u R Y^2)^3) X:=
    ((continuousAt_const (y:=1)).add (U.pow 2)).pow 3
  have P:0<1+u R X^2:=by positivity
  constructor
  · apply continuousAt_pi.2
    intro i
    exact ((A i).const_mul (L^3)).div ((Z.pow 2).mul H2) (mul_ne_zero (pow_ne_zero _ zp.ne') (pow_ne_zero _ P.ne'))
  · apply continuousAt_pi.2
    intro i
    have W:ContinuousAt (fun Y:X4=>4*u R Y*(u1 R Y i)^2/(Y 0^2*(1+u R Y^2)^3)) X:=
      (((U.const_mul 4).mul ((A i).pow 2)).div ((Z.pow 2).mul H3)
        (mul_ne_zero (pow_ne_zero _ zp.ne') (pow_ne_zero _ P.ne')))
    unfold dDens
    by_cases h:i=0
    · simp only [if_pos h]
      have V:=((B i).div (Z.pow 2) (pow_ne_zero _ zp.ne')).sub
          (((A i).const_mul 2).div (Z.pow 3) (pow_ne_zero _ zp.ne'))
      exact (((V.div H2 (pow_ne_zero _ P.ne')).sub W).const_mul _)
    · simp only [if_neg h]
      have V:=((B i).div (Z.pow 2) (pow_ne_zero _ zp.ne')).sub (continuousAt_const (y:=0))
      exact (((V.div H2 (pow_ne_zero _ P.ne')).sub W).const_mul _)

#print axioms continuous_u_data
#print axioms continuous_density
end AdS5CFT4.Gauge.BitThread

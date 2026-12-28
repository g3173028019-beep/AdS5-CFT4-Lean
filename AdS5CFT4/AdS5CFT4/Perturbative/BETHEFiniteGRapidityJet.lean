import AdS5CFT4.Perturbative.BETHEFiniteGPhysicalGaudin
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Physical finite-g rapidity derivative and genuine local inverse.
At nonzero sin(p/2) the actual radical rapidity has strictly negative
derivative, independent of a guessed energy parametrization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology

def uSlope(g p:ℝ):ℝ:= -(1+16*g^2*sin (p/2)^4)/(4*energy g p*sin (p/2)^2)

theorem energy_jet(g p:ℝ):
    HasDerivAt (energy g) (8*g^2*sin (p/2)*cos (p/2)/energy g p) p:=by
  have S:HasDerivAt (fun x:ℝ=>sin (x/2)) (cos (p/2)*(1/2)) p:=
    by simpa only [Function.comp_def,id_eq] using
      (Real.hasDerivAt_sin (p/2)).comp p ((hasDerivAt_id p).div_const 2)
  have H:HasDerivAt (fun x:ℝ=>1+16*g^2*sin (x/2)^2)
      (16*g^2*(2*sin (p/2)*(cos (p/2)*(1/2)))) p:=by
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using ((S.pow 2).const_mul (16*g^2)).const_add 1
  have J:HasDerivAt (energy g)
      (16*g^2*(2*sin (p/2)*(cos (p/2)*(1/2)))/(2*energy g p)) p:=
    H.sqrt (by positivity : (1+16*g^2*sin (p/2)^2:ℝ)≠0)
  have F:16*g^2*(2*sin (p/2)*(cos (p/2)*(1/2)))/(2*energy g p)=
    8*g^2*sin (p/2)*cos (p/2)/energy g p:=by ring
  rwa [F] at J

theorem slope_algebra(E s c g:ℝ)(P:E≠0)(N:s≠0)(H:E^2=1+16*g^2*s^2)
    (K:s^2+c^2=1):
    ((8*g^2*s*c/E*c+E*(-s/2))*(2*s)-(E*c)*(2*(c/2)))/(2*s)^2=
      -(1+16*g^2*s^4)/(4*E*s^2):=by
  field_simp [P,N]
  linear_combination 4*((16*g^2*s^2-E^2)*K-H)

theorem halfSin_jet(p:ℝ):HasDerivAt (fun x:ℝ=>sin (x/2)) (cos (p/2)/2) p:=by
  have H:=(Real.hasDerivAt_sin (p/2)).comp p ((hasDerivAt_id p).div_const (2:ℝ))
  simpa only [Function.comp_def,id_eq,div_eq_mul_inv,one_mul] using H

theorem halfCos_jet(p:ℝ):HasDerivAt (fun x:ℝ=>cos (x/2)) (-sin (p/2)/2) p:=by
  have H:=(Real.hasDerivAt_cos (p/2)).comp p ((hasDerivAt_id p).div_const (2:ℝ))
  simpa only [Function.comp_def,id_eq,div_eq_mul_inv,one_mul,neg_mul] using H

theorem rapidity_jet(g p:ℝ)(S:sin (p/2)≠0):
    HasDerivAt (rapidity g) (uSlope g p) p:=by
  have E:0<energy g p:=energy_pos g p
  have H:energy g p^2=1+16*g^2*sin (p/2)^2:=by unfold energy;exact sq_sqrt (by positivity)
  have C:=halfCos_jet p
  have I:=halfSin_jet p
  have J:HasDerivAt (rapidity g)
      (((8*g^2*sin (p/2)*cos (p/2)/energy g p*cos (p/2)+energy g p*(-sin (p/2)/2))*
        (2*sin (p/2))-(energy g p*cos (p/2))*(2*(cos (p/2)/2)))/(2*sin (p/2))^2) p:=
    by
      have M:HasDerivAt (fun x:ℝ=>energy g x*cos (x/2))
          (8*g^2*sin (p/2)*cos (p/2)/energy g p*cos (p/2)+energy g p*(-sin (p/2)/2)) p:=
        (energy_jet g p).mul C
      have D:HasDerivAt (fun x:ℝ=>2*sin (x/2)) (2*(cos (p/2)/2)) p:=I.const_mul 2
      have Q:=M.div D (mul_ne_zero (by norm_num) S)
      exact Q
  rw [slope_algebra (energy g p) (sin (p/2)) (cos (p/2)) g E.ne' S H (sin_sq_add_cos_sq _)] at J
  exact J

theorem uSlope_negative(g p:ℝ)(S:sin (p/2)≠0):uSlope g p<0:=by
  unfold uSlope
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (mul_pos (mul_pos (by norm_num) (energy_pos g p)) (sq_pos_of_ne_zero S))

theorem uSlope_even(g p:ℝ):uSlope g (-p)=uSlope g p:=by
  unfold uSlope
  rw [energy_even,show -p/2= -(p/2) by ring,Real.sin_neg]
  ring

theorem rapidity_contDiff(g p:ℝ)(S:sin (p/2)≠0):
    ContDiffAt ℝ 1 (rapidity g) p:=by
  have E:ContDiffAt ℝ 1 (energy g) p:=by
    unfold energy
    exact (by fun_prop:ContDiffAt ℝ 1 (fun x:ℝ=>1+16*g^2*sin (x/2)^2) p).sqrt (by positivity)
  unfold rapidity
  exact (E.mul (by fun_prop)).div (by fun_prop) (mul_ne_zero (by norm_num) S)

theorem rapidity_strict_jet(g p:ℝ)(S:sin (p/2)≠0):
    HasStrictDerivAt (rapidity g) (uSlope g p) p:=
  (rapidity_contDiff g p S).hasStrictDerivAt (rapidity_jet g p S) (by norm_num)

def pInverse(g p:ℝ)(S:sin (p/2)≠0):ℝ→ℝ:=
  (rapidity_strict_jet g p S).localInverse _ _ _ (uSlope_negative g p S).ne

theorem inverse_deriv(g p:ℝ)(S:sin (p/2)≠0):
    HasDerivAt (pInverse g p S) (uSlope g p)⁻¹ (rapidity g p):=
  ((rapidity_strict_jet g p S).to_localInverse (uSlope_negative g p S).ne).hasDerivAt

theorem inverse_point(g p:ℝ)(S:sin (p/2)≠0):
    pInverse g p S (rapidity g p)=p:=
  ((rapidity_strict_jet g p S).eventually_left_inverse (uSlope_negative g p S).ne).self_of_nhds

theorem inverse_right(g p:ℝ)(S:sin (p/2)≠0):
    ∀ᶠ u in 𝓝 (rapidity g p),rapidity g (pInverse g p S u)=u:=
  (rapidity_strict_jet g p S).eventually_right_inverse (uSlope_negative g p S).ne

#print axioms rapidity_jet
#print axioms inverse_deriv
#print axioms inverse_right
end AdS5CFT4.Perturbative.BetheFiniteG

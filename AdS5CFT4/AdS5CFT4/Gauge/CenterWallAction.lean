import AdS5CFT4.Gauge.CenterWallTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact finite-action heteroclinic and measured action integral.
The free real gradient problem fixes A,B>0 by thermal action coefficients.
The right-reflected half is required to glue with the same center slope. -/
noncomputable section
namespace AdS5CFT4.Gauge.CenterWall
open Real Filter Set MeasureTheory
open scoped Topology

def primitive (q:ℝ) : ℝ := -(slope q^3-(2/5)*slope q^5)/4

theorem primitive_deriv {q:ℝ} (hq:q<3/4) :
    HasDerivAt primitive (q*slope q) q := by
  have hz:0<3/2-2*q:=by linarith
  have d:HasDerivAt slope (-1/slope q) q:=by
    unfold slope
    have H:= (hasDerivAt_sqrt hz.ne').comp q (((hasDerivAt_id q).const_mul 2).const_sub (3/2))
    convert H using 1 <;> simp [Function.comp_def,id] <;> ring
  have s:slope q≠0:=sqrt_ne_zero'.mpr hz
  have sq:slope q^2=3/2-2*q:=sq_sqrt hz.le
  have a:=((d.pow 3).sub ((d.pow 5).const_mul (2/5))).neg.div_const 4
  apply a.congr_deriv
  simp only [Nat.cast_ofNat,Pi.pow_apply]
  norm_num
  field_simp [s]
  have h4:(slope q)^4=(slope q)^2*(3/2-2*q):=by rw [←sq]; ring
  nlinarith [sq,h4]

theorem primitive_jump : primitive (1/2)-primitive 0=(3*sqrt 3-2)/(20*sqrt 2) := by
  have e (q:ℝ) (h:q≤3/4) :
      primitive q = -slope q*((3/2-2*q)-(2/5)*(3/2-2*q)^2)/4:=by
    have sq:slope q^2=3/2-2*q:=sq_sqrt (by linarith)
    unfold primitive
    rw [show slope q^3=slope q*(slope q)^2 by ring,
        show slope q^5=slope q*((slope q)^2)^2 by ring,sq]
    ring
  rw [e (1/2) (by norm_num),e 0 (by norm_num)]
  norm_num [slope]
  ring

theorem primitive_continuous : Continuous primitive := by unfold primitive slope;fun_prop

def halfEnergy (B c x : ℝ) : ℝ := 2*B*(tail c x)^2*slope (tail c x)^2

theorem half_integral {B c:ℝ} (hB:0<B) (hc:0<c) :
    (∫ x in Ioi (0:ℝ),halfEnergy B c x) =
      (2*B/c)*(primitive (1/2)-primitive 0) := by
  let F:=fun x=>-(2*B/c)*primitive (tail c x)
  have D : ∀x∈Ici (0:ℝ),HasDerivAt F (halfEnergy B c x) x:=by
    intro x hx
    have hp:tail c x<3/4:=by linarith [(tail_range hc hx).2]
    have H:=((primitive_deriv hp).comp x (actual_first_order hc hx)).const_mul (-(2*B/c))
    apply H.congr_deriv
    unfold halfEnergy
    field_simp [hc.ne']
  have E : ∀ x∈Ici (0:ℝ),0≤halfEnergy B c x:=by
    intro x hx
    unfold halfEnergy
    positivity
  have H: Tendsto F atTop (𝓝 (-(2*B/c)*primitive 0)):=
    ((primitive_continuous.continuousAt.tendsto.comp (tail_vacuum hc)).const_mul _)
  have S:=integral_Ioi_of_hasDerivAt_of_nonneg' D (fun x hx=>E x (Ioi_subset_Ici_self hx)) H
  rw [S]
  unfold F
  rw [tail_center]
  ring

theorem square_completion {A B q v:ℝ} (hA:0<A) (hB:0<B) :
    A*v^2+B*(q*slope q)^2 - 2*sqrt (A*B)*v*q*slope q =
      (sqrt A*v-sqrt B*q*slope q)^2 := by
  rw [sqrt_mul hA.le]
  linear_combination (norm:=ring_nf) -(v^2)*(sq_sqrt hA.le) - (q*slope q)^2*sq_sqrt hB.le

def whole (c z:ℝ) : ℝ := if z≤0 then tail c (-z) else 1-tail c z

theorem whole_center (c:ℝ) : whole c 0=1/2 := by norm_num [whole,tail_center]

theorem left_center_slope {c:ℝ} (hc:0<c) :
    HasDerivAt (fun z=>tail c (-z)) (c/2*sqrt (1/2)) 0 := by
  have H:HasDerivAt (tail c) (-c*tail c 0*slope (tail c 0)) (-(0:ℝ)):=by
    simpa only [neg_zero] using actual_first_order (x:=0) hc le_rfl
  have a:=H.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  apply a.congr_deriv
  norm_num [tail_center,slope]
  ring

theorem right_center_slope {c:ℝ} (hc:0<c) :
    HasDerivAt (fun z=>1-tail c z) (c/2*sqrt (1/2)) 0 := by
  have a:=(actual_first_order (x:=0) hc le_rfl).const_sub 1
  apply a.congr_deriv
  norm_num [tail_center,slope]
  ring

theorem glued_center {c:ℝ} (hc:0<c) :
    HasDerivAt (whole c) (c/2*sqrt (1/2)) 0 := by
  have a:HasDerivWithinAt (whole c) (c/2*sqrt (1/2)) (Iic 0) 0 :=
    (left_center_slope hc).hasDerivWithinAt.congr
      (fun z hz=> by change z≤0 at hz; simp [whole,hz]) (by simp [whole])
  have b:HasDerivWithinAt (whole c) (c/2*sqrt (1/2)) (Ici 0) 0 :=
    (right_center_slope hc).hasDerivWithinAt.congr
      (fun z hz=>by
        by_cases h:z≤0
        · have Z:z=0:=le_antisymm h hz
          subst z
          norm_num [whole,tail_center]
        · simp [whole,h])
      (by norm_num [whole,tail_center])
  have H:=a.union b
  rw [Iic_union_Ici,hasDerivWithinAt_univ] at H
  exact H

#print axioms primitive_deriv
#print axioms half_integral
#print axioms square_completion
#print axioms glued_center
end AdS5CFT4.Gauge.CenterWall

import AdS5CFT4.SUSY.SpinningStressFrame
/-! The literal four-dimensional trace correction is needed when extracting
T_nn from a null-polarization representative. The six possible stress-leg
products follow from the actual embedding invariants, not guessed angular
weights. The harmonic completion is independent of an added u² term. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open BigOperators Complex MeasureTheory

def stressAxis(i:Fin 4):Four:=Pi.single i 1

def radialRead(s:S)(f:Four→ℂ):ℂ:=
  f (real4 s.val) - (∑i:Fin 4,f (stressAxis i))/4

@[simp] lemma dot_axis(x:Four)(i:Fin 4):dot x (stressAxis i)=x i:=by
  simp [dot,stressAxis,Pi.single_apply,mul_ite]

lemma trace_read_add(s:S)(f g:Four→ℂ):
    radialRead s (fun u=>f u+g u)=radialRead s f+radialRead s g:=by
  simp only [radialRead,Finset.sum_add_distrib]
  ring

lemma trace_read_mul(s:S)(c:ℂ)(f:Four→ℂ):
    radialRead s (fun u=>c*f u)=c*radialRead s f:=by
  simp only [radialRead,←Finset.mul_sum]
  ring

lemma trace_read_dot_square(s:S):radialRead s (fun u=>dot u u)=0:=by
  have E(i:Fin 4):dot (stressAxis i) (stressAxis i)=1:=by rw [dot_axis]; simp [stressAxis]
  simp only [radialRead,real4_unit s,E,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_num

theorem null_representative_independence(s:S)(c:ℂ)(f:Four→ℂ):
    radialRead s (fun u=>f u+c*dot u u)=radialRead s f:=by
  rw [trace_read_add,trace_read_mul,trace_read_dot_square,mul_zero,add_zero]

lemma actual_trace_product(s:S)(x y:Four):
    radialRead s (fun u=>dot x u*dot y u)=
      dot x (real4 s.val)*dot y (real4 s.val)-dot x y/4:=by
  simp only [radialRead,dot_axis]
  rfl

abbrev v2(s:S)(u:Four):ℂ:=V (pCylinder s) pInfinity pOrigin (stressPolarization s u)
abbrev h12(s:S)(z u:Four):ℂ:=H pOrigin (pCylinder s) (polarization z) (stressPolarization s u)
abbrev h23(s:S)(w u:Four):ℂ:=H (pCylinder s) pInfinity (stressPolarization s u) (polarization w)

lemma h12_reflected(s:S)(z u:Four):h12 s z u=dot (reflected z s) u:=by
  unfold h12
  rw [actual_H12,reflected_pair]

theorem radial_vv(s:S):radialRead s (fun u=>v2 s u*v2 s u)=3/4:=by
  simp_rw [actual_V2,actual_trace_product,real4_unit]
  norm_num

theorem radial_vh12(s:S)(z:Four):
    radialRead s (fun u=>v2 s u*h12 s z u)= -(3/4)*pol z s.val:=by
  simp_rw [actual_V2,h12_reflected,actual_trace_product,real4_unit,
    dot_comm_four (real4 s.val) (reflected z s),reflected_radial]
  ring

theorem radial_vh23(s:S)(w:Four):
    radialRead s (fun u=>v2 s u*h23 s w u)=(3/4)*pol w s.val:=by
  simp_rw [actual_V2,actual_H23,actual_trace_product,real4_unit,dot_comm_four (real4 s.val) w]
  change 1*pol w s.val-pol w s.val/4=3/4*pol w s.val
  ring

theorem radial_h12h12(s:S)(z:Four)(N:dot z z=0):
    radialRead s (fun u=>h12 s z u*h12 s z u)=pol z s.val^2:=by
  simp_rw [h12_reflected,actual_trace_product,reflected_radial,reflected_trace,N]
  ring

theorem radial_h23h23(s:S)(w:Four)(N:dot w w=0):
    radialRead s (fun u=>h23 s w u*h23 s w u)=pol w s.val^2:=by
  simp_rw [actual_H23,actual_trace_product,N]
  change pol w s.val*pol w s.val-0/4=pol w s.val^2
  ring

theorem radial_h12h23(s:S)(z w:Four):
    radialRead s (fun u=>h12 s z u*h23 s w u)=
      -(1/2)*(pol z s.val*pol w s.val)-(1/4)*dot z w:=by
  simp_rw [h12_reflected,actual_H23,actual_trace_product,reflected_radial,
    reflected_pair,dot_comm_four (real4 s.val) w]
  change -pol z s.val*pol w s.val-(dot z w-2*pol z s.val*pol w s.val)/4=_
  ring

#print axioms null_representative_independence
#print axioms actual_trace_product
#print axioms radial_vv
#print axioms radial_vh12
#print axioms radial_vh23
#print axioms radial_h12h12
#print axioms radial_h23h23
#print axioms radial_h12h23
end AdS5CFT4.SUSY.SpinningMarginal

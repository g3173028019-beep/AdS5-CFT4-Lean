import AdS5CFT4.Moduli.RadialAnnulusGeneralDtN
/-! The exact positive-reference impedance form: the effective
radial resistance is the actual integral of the reciprocal
square of the reference solution. The middle local endpoint
terms cancel in gluing, leaving real weighted square completion. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Set MeasureTheory
open scoped Interval

theorem exact_impedance_energy {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b)(A B:ℝ):
    subtractedAction nu q a b (interpolate F a b A B).toProfile=
      (B/F.val b-A/F.val a)^2/reductionPrimitive F a b+
      F.d b/F.val b*B^2-F.d a/F.val a*A^2:=by
  have fa:=F.pos a
  have fb:=F.pos b
  have j:=actual_primitive_positive F ab
  rw [actual_scalar_energy F ab]
  unfold leftResponse rightResponse crossResponse secondaryV secondaryD
  field_simp [fa.ne',fb.ne',j.ne'] <;>ring

theorem primitive_add {nu q:ℝ}(F:PositiveSolution nu q)(a b c:ℝ):
    reductionPrimitive F a b+reductionPrimitive F b c=reductionPrimitive F a c:=by
  unfold reductionPrimitive
  exact intervalIntegral.integral_add_adjacent_intervals
    ((reduction_integrand_cont F).intervalIntegrable a b)
    ((reduction_integrand_cont F).intervalIntegrable b c)

def interfaceValue {nu q:ℝ}(F:PositiveSolution nu q)(a b c A C:ℝ):ℝ:=
  F.val b*(reductionPrimitive F b c*(A/F.val a)+reductionPrimitive F a b*(C/F.val c))/
    reductionPrimitive F a c

theorem actual_impedance_square {nu q a b c:ℝ}(F:PositiveSolution nu q)(ab:a<b)(bc:b<c)(A B C:ℝ):
    subtractedAction nu q a b (interpolate F a b A B).toProfile+
      subtractedAction nu q b c (interpolate F b c B C).toProfile=
      subtractedAction nu q a c (interpolate F a c A C).toProfile+
      (1/reductionPrimitive F a b+1/reductionPrimitive F b c)*
      ((B-interfaceValue F a b c A C)/F.val b)^2:=by
  have fa:=F.pos a
  have fb:=F.pos b
  have fc:=F.pos c
  have p1:=actual_primitive_positive F ab
  have p2:=actual_primitive_positive F bc
  have p3:=actual_primitive_positive F (ab.trans bc)
  rw [exact_impedance_energy F ab,exact_impedance_energy F bc,exact_impedance_energy F (ab.trans bc)]
  unfold interfaceValue
  rw [←primitive_add F a b c]
  have pp:0<reductionPrimitive F a b+reductionPrimitive F b c:=add_pos p1 p2
  field_simp [fa.ne',fb.ne',fc.ne',p1.ne',p2.ne',pp.ne'] <;>ring

theorem actual_general_glue {nu q a b c:ℝ}(F:PositiveSolution nu q)(ab:a<b)(bc:b<c)(A C:ℝ):
    IsLeast (Set.range (fun B=>subtractedAction nu q a b (interpolate F a b A B).toProfile+
      subtractedAction nu q b c (interpolate F b c B C).toProfile))
      (subtractedAction nu q a c (interpolate F a c A C).toProfile):=by
  have p1:=actual_primitive_positive F ab
  have p2:=actual_primitive_positive F bc
  constructor
  · refine ⟨interfaceValue F a b c A C,?_⟩
    dsimp only
    rw [actual_impedance_square F ab bc]
    ring
  · rintro _ ⟨B,rfl⟩
    dsimp only
    rw [actual_impedance_square F ab bc]
    have N:0≤(1/reductionPrimitive F a b+1/reductionPrimitive F b c)*
      ((B-interfaceValue F a b c A C)/F.val b)^2:=by positivity
    linarith

theorem actual_interface_read {nu q a b c:ℝ}(F:PositiveSolution nu q)(ab:a<b)(bc:b<c)(A C:ℝ):
    interfaceValue F a b c A C=(interpolate F a c A C).val b:=by
  have fa:=F.pos a
  have fb:=F.pos b
  have fc:=F.pos c
  have p1:=actual_primitive_positive F ab
  have p2:=actual_primitive_positive F bc
  have p3:=actual_primitive_positive F (ab.trans bc)
  unfold interfaceValue
  change _=A/F.val a*F.val b+(C-A*F.val c/F.val a)/secondaryV F a c*secondaryV F a b
  unfold secondaryV
  rw [←primitive_add F a b c]
  have pp:0<reductionPrimitive F a b+reductionPrimitive F b c:=add_pos p1 p2
  field_simp [fa.ne',fb.ne',fc.ne',p1.ne',p2.ne',pp.ne'] <;>ring

#print axioms exact_impedance_energy
#print axioms actual_general_glue
#print axioms actual_interface_read
end AdS5CFT4.Moduli.RadialAnnulus

import AdS5CFT4.Perturbative.CuspLadderWeakMass

/-! Exact full-line comparison mass of the weak smooth exponential
trial after scaling. Split the two actual Lebesgue half-lines. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Set MeasureTheory

theorem exp_abs_L1_mass {a:ℝ}(A:0<a):
    Integrable (fun x:ℝ=>exp (-a*|x|)) ∧ (∫x:ℝ,exp (-a*|x|))=2/a:=by
  have I:IntegrableOn (fun x:ℝ=>exp (-a*x)) (Ioi (0:ℝ)):=integrableOn_exp_mul_Ioi (neg_neg_of_pos A) _
  have J:IntegrableOn (fun x:ℝ=>exp (a*x)) (Iic (0:ℝ)):=integrableOn_exp_mul_Iic A _
  have E:EqOn (fun x:ℝ=>exp (-a*x)) (fun x:ℝ=>exp (-a*|x|)) (Ioi 0):=fun x X=>by change exp (-a*x)=exp (-a*|x|);rw [abs_of_pos X]
  have F:EqOn (fun x:ℝ=>exp (a*x)) (fun x:ℝ=>exp (-a*|x|)) (Iic 0):=fun x X=>by change exp (a*x)=exp (-a*|x|);rw [abs_of_nonpos X];congr 1;ring
  have U:=I.congr_fun E measurableSet_Ioi
  have V:=J.congr_fun F measurableSet_Iic
  refine ⟨by rw [←integrableOn_univ,←Set.Iic_union_Ioi (a:=(0:ℝ))];exact V.union U,?_⟩
  rw [←setIntegral_univ,←Set.Iic_union_Ioi (a:=(0:ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi V U]
  rw [setIntegral_congr_fun measurableSet_Ioi E.symm, setIntegral_congr_fun measurableSet_Iic F.symm,
    integral_exp_mul_Ioi (neg_neg_of_pos A), integral_exp_mul_Iic A]
  simp
  ring

#print axioms exp_abs_L1_mass
end AdS5CFT4.Perturbative.CuspLadder

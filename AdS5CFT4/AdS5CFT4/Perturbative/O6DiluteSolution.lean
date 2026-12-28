import AdS5CFT4.Perturbative.O6DiluteOperator

/-! True continuum small-B solution of the selected O(6) TBA on the
compact interval, with unique Banach-algebra inverse and uniform
dilute limit. No full thermodynamic branch at arbitrary density is
asserted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Filter Set MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

def cBound(B:ℝ):ℝ:=2 * |B| * cap

def inverseUnit(B:ℝ)(P:cBound B<1):Lˣ:=
  Units.oneSub (op B) ((op_norm B).trans_lt P)

def solve(m B:ℝ)(P:cBound B<1):H:=(((inverseUnit B P)⁻¹:Lˣ):L) (drive m B)

theorem real_equation(m B:ℝ)(P:cBound B<1):
    solve m B P=drive m B+op B (solve m B P):=by
  have E:(1-op B)*(((inverseUnit B P)⁻¹:Lˣ):L)=1:=by
    have J:(inverseUnit B P:L)=1-op B:=by unfold inverseUnit;rw [Units.val_oneSub]
    rw [←J]
    exact (inverseUnit B P).mul_inv
  have T:=congrArg (fun f:L=>f (drive m B)) E
  simp only [mul_apply_eq_comp,sub_apply,one_apply_eq_self] at T
  change solve m B P-op B (solve m B P)=drive m B at T
  exact sub_eq_iff_eq_add.mp T

theorem actual_integral_eq(m B:ℝ)(P:cBound B<1)(x:Domain):
    solve m B P x=m*cosh (B*(x:ℝ))+
      B*∫ y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))*solve m B P y:=by
  -- This integral uses the same explicit domain measure as op.
  have E:=congrArg (fun f:H=>f x) (real_equation m B P)
  simpa only [ContinuousMap.add_apply,op_eval,applyKernel,drive,ContinuousMap.coe_mk] using E

theorem unique_solution(m B:ℝ)(P:cBound B<1)(f:H)(F:f=drive m B+op B f):
    f=solve m B P:=by
  have E:=real_equation m B P
  have D:f-solve m B P=op B (f-solve m B P):=by
    rw [map_sub]
    nth_rw 1 [F,E]
    abel
  have N:‖f-solve m B P‖≤cBound B*‖f-solve m B P‖:=by
    calc _=‖op B (f-solve m B P)‖:=congrArg norm D
         _≤_:= (ContinuousLinearMap.le_opNorm _ _).trans
           (mul_le_mul_of_nonneg_right (op_norm B) (norm_nonneg _))
  have Z:‖f-solve m B P‖=0:=by
    by_contra C
    have V:0<‖f-solve m B P‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm C)
    linarith [mul_lt_mul_of_pos_right P V]
  exact sub_eq_zero.mp (norm_eq_zero.mp Z)

def base(m:ℝ):H:=ContinuousMap.const Domain m

theorem abs_domain(x:Domain):|(x:ℝ)|≤1:=abs_le.mpr x.property

theorem drive_bound(m B:ℝ):‖drive m B‖≤|m| * cosh B:=by
  apply (ContinuousMap.norm_le _ (by positivity [cosh_pos B])).2
  intro x
  change ‖m*cosh (B*(x:ℝ))‖≤_
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (cosh_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg m)
  exact cosh_le_cosh.2 (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_domain x))

theorem drive_error(m B:ℝ):‖drive m B-base m‖≤|m| * (cosh B-1):=by
  apply (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (one_le_cosh _)))).2
  intro x
  change ‖m*cosh (B*(x:ℝ))-m‖≤_
  rw [show m*cosh (B*(x:ℝ))-m=m*(cosh (B*(x:ℝ))-1) by ring,
    norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr (one_le_cosh _))]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (cosh_le_cosh.2 (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_domain x))) 1) (abs_nonneg _)

theorem solve_bound(m B:ℝ)(P:cBound B<1):‖solve m B P‖≤|m| * cosh B/(1-cBound B):=by
  have N:‖solve m B P‖≤|m| * cosh B+cBound B*‖solve m B P‖:=by
    calc _=‖drive m B+op B (solve m B P)‖:=congrArg norm (real_equation m B P)
         _≤_ := (norm_add_le _ _).trans (add_le_add (drive_bound m B)
           ((ContinuousLinearMap.le_opNorm _ _).trans
             (mul_le_mul_of_nonneg_right (op_norm B) (norm_nonneg _))))
  apply (le_div_iff₀ (sub_pos.mpr P)).2
  nlinarith

theorem solve_error(m B:ℝ)(P:cBound B<1):
    ‖solve m B P-base m‖≤cBound B*(|m| * cosh B/(1-cBound B))+|m| * (cosh B-1):=by
  have E:solve m B P-base m=op B (solve m B P)+(drive m B-base m):=by
    nth_rw 1 [real_equation m B P]
    abel
  rw [E]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (drive_error m B)
  calc _≤‖op B‖*‖solve m B P‖:=ContinuousLinearMap.le_opNorm _ _
       _≤cBound B*(|m| * cosh B/(1-cBound B)):=mul_le_mul (op_norm B)
          (solve_bound m B P) (norm_nonneg _) (by unfold cBound;positivity [cap_pos])

def state(m B:ℝ):H:=if P:cBound B<1 then solve m B P else drive m B

theorem state_eq(m B:ℝ)(P:cBound B<1):state m B=solve m B P:=by simp [state,P]

theorem small_event:∀ᶠ B:ℝ in 𝓝 0,cBound B<1:=by
  have C:Continuous cBound:=by unfold cBound;fun_prop
  exact C.continuousAt.eventually_lt continuousAt_const (by norm_num [cBound])

theorem uniform_dilute(m:ℝ):Tendsto (state m) (𝓝 0) (𝓝 (base m)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have C:ContinuousAt (fun B:ℝ=>cBound B*(|m| * cosh B/(1-cBound B))+|m| * (cosh B-1)) 0:=by
    have C:Continuous cBound:=by unfold cBound;fun_prop
    exact (C.continuousAt.mul ((continuous_const.mul Real.continuous_cosh).continuousAt.div
      (continuousAt_const.sub C.continuousAt) (by norm_num [cBound]))).add
      ((Real.continuous_cosh.continuousAt.sub continuousAt_const).const_mul |m|)
  have E:=C.tendsto
  simp [cBound] at E
  apply squeeze_zero' (Eventually.of_forall fun B=>norm_nonneg _) _ E
  filter_upwards [small_event] with B P
  rw [state_eq m B P]
  exact solve_error m B P

#print axioms real_equation
#print axioms unique_solution
#print axioms uniform_dilute
end AdS5CFT4.Perturbative.O6Dilute

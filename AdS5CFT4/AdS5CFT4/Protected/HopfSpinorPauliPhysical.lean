import AdS5CFT4.Protected.HopfSpinorPauliCore
import AdS5CFT4.Moduli.EqualRKKCurvature
/-! Apply the real circle spin connection to the actual equal-charge
S5 Hopf uplift. The horizontal contact curvature is 2J/L, electric
external curvature is F/√3, and the physical Hopf Reeb direction
is the internal north-frame first tangent Γ_S^0. Subtract the
round-background Dirac spin connection so it is not counted twice. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Hopf
open Real Matrix Finset
open AdS5CFT4.Moduli.CircleKK AdS5CFT4.Moduli.EqualR
open AdS5CFT4.SUSY.IIBSpin
open scoped Classical BigOperators

def actualCliff:Ten→M32
 | .inl (.inl i)=>GA i
 | .inl (.inr i)=>GS i.succ
 | .inr _=>GS 0

lemma actual_base_sign(b:Base):(baseEta b)^2=1:=by
 rcases b with a|a
 · simp [baseEta,extSign] <;>split_ifs<;>norm_num
 · simp [baseEta,cpEta]

lemma actual_fiber_anti(b:Base):actualCliff vertical*actualCliff (.inl b)=
 -(actualCliff (.inl b)*actualCliff vertical):=by
 rcases b with i|i
 · exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact crossCliff i 0)
 · have H:=sCliff 0 i.succ
   rw [if_neg (Ne.symm (Fin.succ_ne_zero i))] at H
   exact eq_neg_of_add_eq_zero_left H

theorem actual_Hopf_metric_Pauli(L E:ℝ):
 metricDirac baseEta (Kcurv L E) actualCliff=(1/8:ℂ) • pauli (Kcurv L E) actualCliff:=
 actual_metric_pauli baseEta (Kcurv L E) actualCliff actual_base_sign (Kcurv_anti L E) actual_fiber_anti

def electricCurv(E:ℝ):Base→Base→ℝ
 | .inl a,.inl b=>extElectric (E/sqrt 3) a b
 | _,_=>0

lemma curvature_split(L E:ℝ):Kcurv L E=Kcurv L 0+electricCurv E:=by
 funext a b
 rcases a with a|a<;>rcases b with b|b<;>simp [Kcurv,electricCurv,extElectric,Pi.add_apply]

lemma pauli_add{ι:Type*}[Fintype ι](F G:ι→ι→ℝ)(C:Lift ι→M32):
 pauli (F+G) C=pauli F C+pauli G C:=by
 unfold pauli
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro a _
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro b _
 simp [Pi.add_apply,add_smul]

lemma electric_anti:GA 1*GA 0= -(GA 0*GA 1):=by
 have H:=aCliff 1 0
 rw [if_neg (by decide)] at H
 exact eq_neg_of_add_eq_zero_left H

theorem physical_electric_pauli(E:ℝ):
 pauli (electricCurv E) actualCliff=
 ((2*E/sqrt 3:ℝ):ℂ) • (GA 0*GA 1*GS 0):=by
 unfold pauli
 simp [Fintype.sum_sum_type,Fin.sum_univ_succ,electricCurv,extElectric,actualCliff,vertical]
 rw [electric_anti]
 simp [neg_mul,neg_smul,smul_neg]
 push_cast
 module

/-- Actual additional five-dimensional electric coupling from the
metric spin connection alone. All intrinsic round Hopf terms
cancel by taking the difference from the same round background. -/
theorem true_external_metric_pauli(L E:ℝ):
 metricDirac baseEta (Kcurv L E) actualCliff-
 metricDirac baseEta (Kcurv L 0) actualCliff=
 ((E/(4*sqrt 3):ℝ):ℂ) • (GA 0*GA 1*GS 0):=by
 rw [actual_Hopf_metric_Pauli,actual_Hopf_metric_Pauli,curvature_split L E,pauli_add,smul_add,
   add_sub_cancel_left,physical_electric_pauli,smul_smul]
 push_cast
 congr 1
 ring

#print axioms actual_Hopf_metric_Pauli
#print axioms true_external_metric_pauli
end AdS5CFT4.Protected.Dilatino.Hopf

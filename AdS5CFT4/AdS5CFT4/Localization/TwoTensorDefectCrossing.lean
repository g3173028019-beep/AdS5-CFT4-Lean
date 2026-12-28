import AdS5CFT4.Localization.TwoTensorCasimir
import AdS5CFT4.Perturbative.WilsonWebColor
/-! Physical crossed-minus-disconnected color at two marked
transverse scalar insertions for the actual symmetric/exterior two-index
representation. The double commutator is transferred via the true
representation action, not replaced by a planar trace. -/
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace AdS5CFT4.Localization.TwoTensorRep
open AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def genLinear (N:ℕ):M N→ₗ[ℂ] K N where
  toFun := gen
  map_add' A B:=by unfold gen;simp [Matrix.add_kronecker,Matrix.kronecker_add];abel
  map_smul' c A:=by unfold gen;simp [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_add]

theorem gen_bracket (A B:M N):gen (A*B-B*A)=gen A*gen B-gen B*gen A:=by
  have H:gen (A*B-B*A)=gen (A*B)-gen (B*A):=(genLinear N).map_sub _ _
  rw [H]
  unfold gen
  simp only [Matrix.add_mul,Matrix.mul_add,
    ←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  abel

theorem fund_double_commutator (h:0<N)(B:TraceBasis N ι)(A:M N)(Z:A.trace=0):
    (∑a:ι,(B.T a*(B.T a*A-A*B.T a)-(B.T a*A-A*B.T a)*B.T a))=(N:ℂ) • A:=by
  let F:=AdS5CFT4.Perturbative.WilsonWeb.CF N
  have C:∑a:ι,B.T a*B.T a=F • (1:M N):=AdS5CFT4.Perturbative.WilsonWeb.actual_quadratic h B
  have D:=AdS5CFT4.Perturbative.WilsonWeb.sandwich h B A
  simp only [Z,zero_div,zero_smul,zero_sub] at D
  simp only [Matrix.mul_sub,Matrix.sub_mul,←Matrix.mul_assoc,sum_sub_distrib]
  have G:(∑a:ι,B.T a*B.T a*A)=F • A:=by rw [←Matrix.sum_mul,C,Matrix.smul_mul,Matrix.one_mul]
  have H:(∑a:ι,A*B.T a*B.T a)=F • A:=by simp_rw [Matrix.mul_assoc];rw [←Matrix.mul_sum,C,Matrix.mul_smul,Matrix.mul_one]
  rw [G,D,H]
  ext i j
  dsimp [F,AdS5CFT4.Perturbative.WilsonWeb.CF]
  try simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne']
  ring

theorem rep_double_commutator (h:0<N)(B:TraceBasis N ι)(A:M N)(Z:A.trace=0):
    (∑a:ι,(gen (B.T a)*(gen (B.T a)*gen A-gen A*gen (B.T a))-
      (gen (B.T a)*gen A-gen A*gen (B.T a))*gen (B.T a)))=(N:ℂ) • gen A:=by
  have H:=congrArg (genLinear N) (fund_double_commutator h B A Z)
  rw [map_sum,map_smul] at H
  change (∑a:ι,gen (B.T a*(B.T a*A-A*B.T a)-(B.T a*A-A*B.T a)*B.T a))=(N:ℂ) • gen A at H
  simp_rw [gen_bracket] at H
  exact H

def markedSand (B:TraceBasis N ι)(A:M N):K N:=∑a:ι,gen (B.T a)*gen A*gen (B.T a)
theorem rep_double_expand (h:0<N)(B:TraceBasis N ι)(A:M N)(Z:A.trace=0):
    rawCasimir B*gen A-2 • markedSand B A+gen A*rawCasimir B=(N:ℂ) • gen A:=by
  have H:=rep_double_commutator h B A Z
  simp only [Matrix.mul_sub,Matrix.sub_mul,←Matrix.mul_assoc,sum_sub_distrib] at H
  have E:(∑a:ι,gen (B.T a)*gen (B.T a)*gen A)=rawCasimir B*gen A:=by unfold rawCasimir;rw [Matrix.sum_mul]
  have F:(∑a:ι,gen A*gen (B.T a)*gen (B.T a))=gen A*rawCasimir B:=by unfold rawCasimir;simp [Matrix.mul_assoc,Matrix.mul_sum]
  rw [E,F] at H
  unfold markedSand
  rw [←H,two_smul]
  abel

theorem projected_sandwich (h:0<N)(B:TraceBasis N ι){e:ℂ}(E:e^2=1)(A:M N)(Z:A.trace=0):
    proj e*markedSand B A=((N:ℂ)-2/(N:ℂ)+e-(N:ℂ)/2) • (proj e*gen A):=by
  let c:ℂ:=(N:ℂ)-2/(N:ℂ)+e
  have H:=congrArg (fun X:K N↦proj e*X) (rep_double_expand h B A Z)
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc] at H
  have G:proj e*rawCasimir B*gen A=c • (proj e*gen A):=by rw [actual_casimir h B E,Matrix.smul_mul]
  have J:proj e*gen A*rawCasimir B=c • (proj e*gen A):=by
    rw [gen_comm,Matrix.mul_assoc,actual_casimir h B E,Matrix.mul_smul,←gen_comm]
  rw [G,J] at H
  ext i j
  have F:=congrArg (fun X:K N↦X i j) H
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at F ⊢
  linear_combination -F/2

theorem true_relative_mark (h:0<N)(B:TraceBasis N ι){e:ℂ}(E:e^2=1)(A:M N)(Z:A.trace=0):
    proj e*markedSand B A-proj e*rawCasimir B*gen A=(-(N:ℂ)/2) • (proj e*gen A):=by
  rw [projected_sandwich h B E A Z,actual_casimir h B E,Matrix.smul_mul,←sub_smul]
  congr 1
  ring

theorem physical_crossed_color(h:0<N)(B:TraceBasis N ι){e:ℂ}(E:e^2=1):
    (∑a:ι,((proj e*markedSand B (B.T a)-proj e*rawCasimir B*gen (B.T a))*gen (B.T a)).trace)=
      (-(N:ℂ)/2)*((proj e*rawCasimir B).trace):=by
  simp_rw [true_relative_mark h B E _ (B.traceless _),Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc,
    ←mul_sum,←Matrix.trace_sum,←Matrix.mul_sum]
  rfl
#print axioms physical_crossed_color
end AdS5CFT4.Localization.TwoTensorRep

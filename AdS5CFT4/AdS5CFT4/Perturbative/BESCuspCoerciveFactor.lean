import Mathlib.Analysis.InnerProductSpace.LaxMilgram
/-! # Two positive operators and the doubled ordered-product resolvent.
This theorem uses actual real Hilbert coercivity, not diagonalization,
commutativity or an operator-norm convergence assumption. It applies to
the doubled BES dressing after the separately established kernel and
Fubini identifications. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
local notation "EndV" => (V→L[ℝ]V)
def OpPositive(T:EndV):Prop:=∀x:V,0≤⟪T x,x⟫_ℝ
def OpCoercive(T:EndV):Prop:=∀x:V,‖x‖^2≤⟪T x,x⟫_ℝ
def opBilin(T:EndV):V→L[ℝ]V→L[ℝ]ℝ:=(innerSL ℝ).comp T
theorem bilin_coercive(T:EndV)(P:OpCoercive T):IsCoercive (opBilin T):=by
  refine ⟨1,by norm_num,fun x=>?_⟩
  change 1*‖x‖*‖x‖≤⟪T x,x⟫_ℝ
  rw [one_mul,←sq]
  exact P x
def coerciveEquiv(T:EndV)(P:OpCoercive T):V≃L[ℝ]V:=(bilin_coercive T P).continuousLinearEquivOfBilin
theorem coercive_apply(T:EndV)(P:OpCoercive T)(x:V):coerciveEquiv T P x=T x:=by
  apply ext_inner_right ℝ
  intro y
  exact (bilin_coercive T P).continuousLinearEquivOfBilin_apply x y
def doubled(T:EndV):EndV:=(1:EndV)+(2:ℝ)•T
theorem doubled_eval(T:EndV)(x:V):doubled T x=x+(2:ℝ)•T x:=rfl
theorem doubled_coercive(T:EndV)(P:OpPositive T):OpCoercive (doubled T):=by
  intro x
  rw [doubled_eval,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  linarith [P x]
def DEquiv(T:EndV)(P:OpPositive T):V≃L[ℝ]V:=coerciveEquiv (doubled T) (doubled_coercive T P)
theorem D_apply(T:EndV)(P:OpPositive T)(x:V):DEquiv T P x=x+(2:ℝ)•T x:=by rw [DEquiv,coercive_apply,doubled_eval]
theorem inverse_positive(T:EndV)(P:OpPositive T):
    OpPositive ((DEquiv T P).symm.toContinuousLinearMap):=by
  intro y
  let x:V:=(DEquiv T P).symm y
  have W:DEquiv T P x=y:=(DEquiv T P).apply_symm_apply y
  have N:=doubled_coercive T P x
  rw [←coercive_apply (doubled T) (doubled_coercive T P) x] at N
  change ‖x‖^2≤⟪DEquiv T P x,x⟫_ℝ at N
  rw [W,real_inner_comm] at N
  exact (sq_nonneg _).trans N
def middle(A B:EndV)(P:OpPositive B):EndV:=((DEquiv B P).symm.toContinuousLinearMap)+doubled A
theorem middle_coercive(A B:EndV)(P:OpPositive A)(Q:OpPositive B):OpCoercive (middle A B Q):=by
  intro x
  change ‖x‖^2≤⟪(DEquiv B Q).symm x+doubled A x,x⟫_ℝ
  rw [inner_add_left]
  have U:=inverse_positive B Q x
  have W:=doubled_coercive A P x
  change 0≤⟪(DEquiv B Q).symm x,x⟫_ℝ at U
  linarith
def FOp(A B:EndV):EndV:=(1:EndV)+A+B+(2:ℝ)•(B.comp A)
theorem F_eval(A B:EndV)(x:V):FOp A B x=x+A x+B x+(2:ℝ)•B (A x):=rfl
theorem factor_eval(A B:EndV)(Q:OpPositive B)(x:V):
    DEquiv B Q (middle A B Q x)=(2:ℝ)•FOp A B x:=by
  change DEquiv B Q ((DEquiv B Q).symm x+doubled A x)=_
  rw [map_add,(DEquiv B Q).apply_symm_apply,D_apply,doubled_eval,map_add,map_smul,F_eval]
  module
/-- Every forcing has one and only one solution for any two bounded
positive operators, without an upper bound on the norm or the coupling. -/
theorem doubled_resolvent(A B:EndV)(P:OpPositive A)(Q:OpPositive B)(y:V):
    ∃!x:V,FOp A B x=y:=by
  let D:=DEquiv B Q
  let M:=coerciveEquiv (middle A B Q) (middle_coercive A B P Q)
  let x:=M.symm (D.symm ((2:ℝ)•y))
  have E (z:V):D (M z)=(2:ℝ)•FOp A B z:=by
    unfold D M
    rw [coercive_apply,factor_eval]
  have F:D (M x)=(2:ℝ)•y:=by unfold x;rw [M.apply_symm_apply,D.apply_symm_apply]
  have A':FOp A B x=y:=by
    rw [E] at F
    exact (smul_right_inj (by norm_num:(2:ℝ)≠0)).mp F
  refine ⟨x,A',?_⟩
  intro z Z
  apply M.injective
  apply D.injective
  rw [E,E,Z,A']
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.doubled_resolvent

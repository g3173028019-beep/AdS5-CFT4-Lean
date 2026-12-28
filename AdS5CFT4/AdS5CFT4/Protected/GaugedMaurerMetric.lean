import AdS5CFT4.Protected.GaugedMaurerSeries
/-! # Pullback metric of the actual unimodular scalar exponential chart
The leading quadratic action, absence of a cubic derivative vertex and
the quartic commutator coefficient follow from the original trace
Tr[(e^{-X} d e^X)^2], not from commutation of X,dX. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar
open BigOperators Matrix NormedSpace
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
def conv (a b:ℕ→M) (n:ℕ):M:=∑ i ∈ Finset.range (n+1),a i*b (n-i)
lemma conv_sum {a b:ℕ→M} {A B:M} (ha:HasSum a A) (hb:HasSum b B):HasSum (conv a b) (A*B):=by
  rw [←ha.tsum_eq,←hb.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha.summable.norm hb.summable.norm]
  exact (summable_sum_mul_range_of_summable_norm' ha.summable.norm ha.summable hb.summable.norm hb.summable).hasSum
def P (X Y:M):=exp (-X)*dexp X Y
def pc (X Y:M):=conv (E (-X)) (insert X Y)
def mc (X Y:M) (n:ℕ):=(conv (pc X Y) (pc X Y) n).trace
def commutator (X Y:M):=X*Y-Y*X
theorem current_series (X Y:M):HasSum (pc X Y) (P X Y):=
  conv_sum (exp_series_hasSum_exp' (𝕂:=ℂ) (-X)) (dexp_hasSum X Y)
theorem metric_series (X Y:M):HasSum (mc X Y) ((P X Y)^2).trace:=by
  rw [sq];exact (conv_sum (current_series X Y) (current_series X Y)).map traceCL.toAddMonoidHom traceCL.continuous
lemma conv_homogeneous (a b:ℕ→M) (t:ℂ) (n:ℕ):
    conv (fun j=>t^j • a j) (fun j=>t^j • b j) n=t^n • conv a b n:=by
  unfold conv;rw [Finset.smul_sum];apply Finset.sum_congr rfl;intro i hi
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add,show i+(n-i)=n by have:=Finset.mem_range.mp hi;omega]
lemma insert_scale (t:ℂ) (X Y:M) (n:ℕ):insert (t • X) Y n=t^n • insert X Y n:=by
  unfold insert;rw [smul_comm (t^n) (((n+1).factorial:ℂ)⁻¹)];apply congrArg (fun W:M=>((n+1).factorial:ℂ)⁻¹ • W);rw [Finset.smul_sum];apply Finset.sum_congr rfl;intro i hi
  rw [smul_pow,smul_pow,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add,
    show n-i+i=n by have:=Finset.mem_range.mp hi;omega]
lemma current_scaling (t:ℂ) (X Y:M) (n:ℕ):pc (t • X) Y n=t^n • pc X Y n:=by
  have e:E (-(t • X))=fun j=>t^j • E (-X) j:=by funext j;rw [←smul_neg,homogeneous]
  have f:insert (t • X) Y=fun j=>t^j • insert X Y j:=funext (insert_scale t X Y)
  rw [pc,e,f,conv_homogeneous];rfl
lemma metric_scaling (t:ℂ) (X Y:M) (n:ℕ):mc (t • X) Y n=t^n*mc X Y n:=by
  unfold mc;rw [show pc (t • X) Y=(fun j=>t^j • pc X Y j) from funext (current_scaling t X Y),conv_homogeneous,trace_smul,smul_eq_mul]
theorem actual_metric_chart (t:ℂ) (X Y:M):HasSum (fun n=>t^n*mc X Y n) ((P (t • X) Y)^2).trace:=by
  rw [←show mc (t • X) Y=(fun j=>t^j*mc X Y j) from funext (metric_scaling t X Y)];exact metric_series _ _
lemma ins0 (X Y:M):insert X Y 0=Y:=by simp [insert]
lemma ins1 (X Y:M):insert X Y 1=(1/2:ℂ) • (X*Y+Y*X):=by norm_num [insert,Finset.sum_range_succ,Nat.factorial,one_div]
lemma ins2 (X Y:M):insert X Y 2=(1/6:ℂ) • (X^2*Y+X*Y*X+Y*X^2):=by norm_num [insert,Finset.sum_range_succ,Nat.factorial,one_div]
lemma p0 (X Y:M):pc X Y 0=Y:=by simp [pc,conv,ins0,E]
lemma p1 (X Y:M):pc X Y 1= (-(1/2):ℂ) • commutator X Y:=by
  norm_num [pc,conv,ins0,ins1,E,Finset.sum_range_succ,commutator,Nat.factorial]
  module
lemma p2 (X Y:M):pc X Y 2=(1/6:ℂ) • commutator X (commutator X Y):=by
  norm_num [pc,conv,ins0,ins1,ins2,E,Finset.sum_range_succ,commutator,Nat.factorial,smul_mul_assoc,mul_smul_comm,
    mul_sub,sub_mul,mul_add,add_mul,neg_mul,mul_neg,pow_two,Matrix.mul_assoc]
  module
lemma trace_bracket (A B C:M):(A*commutator B C).trace=(commutator A B*C).trace:=by
  unfold commutator;rw [mul_sub,sub_mul,trace_sub,trace_sub,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.trace_mul_cycle A C B]
theorem metric_jets (X Y:M):
    mc X Y 0=(Y^2).trace ∧ mc X Y 1=0 ∧ mc X Y 2= -((commutator X Y)^2).trace/12:=by
  have e:(Y*commutator X Y).trace=0:=by unfold commutator;rw [mul_sub,trace_sub,←Matrix.mul_assoc,Matrix.trace_mul_comm (Y*X) Y];ring
  have k:(Y*commutator X (commutator X Y)).trace= -((commutator X Y)^2).trace:=by
    rw [trace_bracket,show commutator Y X= -commutator X Y by unfold commutator;abel,neg_mul,trace_neg,sq]
  norm_num [mc,conv,Finset.sum_range_succ,p0,p1,p2,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,trace_add,
    Matrix.trace_mul_comm (commutator X Y) Y, Matrix.trace_mul_comm (commutator X (commutator X Y)) Y,e,k,sq]
  <;> ring
end AdS5CFT4.Protected.GaugedScalar
#print axioms AdS5CFT4.Protected.GaugedScalar.metric_jets

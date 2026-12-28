import AdS5CFT4.Perturbative.ThermalHardSpinTrace

/-! The genuine two-fermion-one-vector loop numerator after
the actual euchiral Majorana gamma trace. P,Q have only
physical four components in the dimensionally reduced
graph, but the gamma/polarization index still runs over
all ten. The 1/2 factor in mwTrace is Majorana; the remaining
two-vertex graph symmetry factor is a separate input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Finset Matrix
open AdS5CFT4.SUSY.IIBSpin

def slash(P:E10→ℂ):M32:=∑i,P i • euGamma i

theorem mwTrace_sum {ι:Type*}[Fintype ι](X:ι→M32):
    mwTrace (∑i,X i)=∑i,mwTrace (X i):=by
  unfold mwTrace
  rw [Matrix.mul_sum,Matrix.trace_sum,Finset.sum_div]

theorem mwTrace_smul(c:ℂ)(X:M32):mwTrace (c • X)=c*mwTrace X:=by
  unfold mwTrace
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  ring

theorem actual_slash_pair(P Q:E10→ℂ):
    mwTrace (slash P*slash Q)=8*(∑i,P i*Q i):=by
  unfold slash
  rw [Matrix.sum_mul,mwTrace_sum]
  have A(i:E10):mwTrace ((P i • euGamma i)*(∑j:E10,Q j • euGamma j))=
      ∑j:E10,P i*(Q j*(8*eδ i j)):=by
    rw [Matrix.smul_mul,mwTrace_smul,Matrix.mul_sum,mwTrace_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_smul,mwTrace_smul,actual_mw_pair]
  simp_rw [A]
  have H(i j:E10):P i*(Q j*(8*eδ i j))=if i=j then 8*(P i*Q i) else 0:=by
    by_cases E:i=j <;>simp [eδ,E] <;>ring
  simp_rw [H]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]

theorem slash_flip(P:E10→ℂ):
    ∑k:E10,euGamma k*slash P*euGamma k=(-8:ℂ) • slash P:=by
  unfold slash
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.smul_sum,sum_gamma_flip,smul_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i _;rw [smul_smul,mul_comm (P i)]

theorem full_fermion_numerator(P Q:E10→ℂ):
    ∑k:E10,mwTrace (euGamma k*slash P*euGamma k*slash Q)= -64*(∑i,P i*Q i):=by
  rw [←mwTrace_sum,←Matrix.sum_mul,slash_flip,Matrix.smul_mul,mwTrace_smul,actual_slash_pair]
  ring

#print axioms full_fermion_numerator
end AdS5CFT4.Perturbative.ThermalHard

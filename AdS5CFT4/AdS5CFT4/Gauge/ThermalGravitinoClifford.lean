import AdS5CFT4.Gauge.ThermalDilatinoOperator
/-! Local Rarita–Schwinger Clifford reduction in the independently
measured neutral black D3 Lorentz frame order (r,x¹,x²,x³,t).
The antisymmetric Clifford expansion is the same mathematical
identity as Protected.GravitinoTransverse, applied here to the
different actual gamma representation and time slot. A physical
vector-spinor jet includes both vector and spin connections.
The selected mass sign matches the radial Dirac convention of
Erdmenger–Steinfurt arXiv:1302.1869, Eq.(3.3); opposite mass
sign exchanges radial chirality. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalGravitino
open Matrix Complex Finset AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix eta gamma)
open scoped BigOperators
abbrev V:=Spin→ℂ
abbrev VectorSpin:=Ix→V
abbrev Jet:=Ix→VectorSpin

def metric(a b:Ix):ℂ:=if a=b then (eta a:ℂ) else 0
def gamma2(a b:Ix):Mat:=if a=b then 0 else gamma a*gamma b
def gamma3(a b c:Ix):Mat:=if a=b∨a=c∨b=c then 0 else gamma a*gamma b*gamma c
lemma gamma2_expand(a b:Ix):
    gamma2 a b=gamma a*gamma b-metric a b • (1:Mat):=by
  unfold gamma2 metric
  by_cases h:a=b
  · subst b;rw [if_pos rfl,if_pos rfl,RNDirac.gamma_square,sub_self]
  · simp [h]
lemma gamma3_expand(a b c:Ix):
    gamma3 a b c=gamma a*gamma b*gamma c-
      metric a b • gamma c+metric a c • gamma b-metric b c • gamma a:=by
  unfold gamma3 metric
  by_cases h:a=b
  · subst b
    by_cases e:a=c
    · subst c;rw [RNDirac.gamma_square,smul_mul_assoc,one_mul];simp
    · rw [RNDirac.gamma_square,smul_mul_assoc,one_mul];simp [e]
  by_cases e:a=c
  · subst c
    rw [mul_assoc,RNDirac.gamma_anti (Ne.symm h),mul_neg,←mul_assoc,RNDirac.gamma_square,smul_mul_assoc,one_mul]
    simp [h,Ne.symm h]
  by_cases f:b=c
  · subst c
    rw [mul_assoc,RNDirac.gamma_square,mul_smul_comm,mul_one]
    simp [h]
  simp [h,e,f]
def trace(ψ:VectorSpin):V:=∑a:Ix,gamma a *ᵥ ψ a
def covDiv(A:Jet):V:=∑b:Ix,(eta b:ℂ) • A b b
def diracVector(A:Jet)(a:Ix):V:=∑b:Ix,gamma b*ᵥA b a
def derivativeRS(a:Ix)(A:Jet):V:=∑b:Ix,∑c:Ix,gamma3 a b c*ᵥA b c
def massRS(a:Ix)(ψ:VectorSpin):V:=∑c:Ix,gamma2 a c*ᵥψ c
def originalRS(m:ℂ)(a:Ix)(ψ:VectorSpin)(A:Jet):V:=derivativeRS a A+m • massRS a ψ
lemma metric_sum(a:Ix)(v:Ix→V):
    (∑b:Ix,metric a b • v b)=(eta a:ℂ) • v a:=by
  rw [sum_eq_single a]
  · simp [metric]
  · intro b hb h;simp [metric,Ne.symm h]
  · simp
theorem actual_mass(a:Ix)(ψ:VectorSpin)(h:trace ψ=0):
    massRS a ψ= -(eta a:ℂ) • ψ a:=by
  unfold massRS
  simp_rw [gamma2_expand,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    sum_sub_distrib,←Matrix.mulVec_mulVec,←Matrix.mulVec_sum,metric_sum]
  rw [show (∑c:Ix,gamma c*ᵥψ c)=trace ψ from rfl,h,Matrix.mulVec_zero,zero_sub,neg_smul]
theorem actual_derivative(a:Ix)(A:Jet)(ht:∀b:Ix,trace (A b)=0)(hd:covDiv A=0):
    derivativeRS a A=(eta a:ℂ) • diracVector A a:=by
  have E(b c:Ix):gamma3 a b c*ᵥA b c=
      gamma a*ᵥ(gamma b*ᵥ(gamma c*ᵥA b c))-
      metric a b • (gamma c*ᵥA b c)+metric a c • (gamma b*ᵥA b c)-
      metric b c • (gamma a*ᵥA b c):=by
    rw [gamma3_expand]
    simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  have E1(b:Ix):(∑c:Ix,gamma a*ᵥ(gamma b*ᵥ(gamma c*ᵥA b c)))=0:=by
    rw [←Matrix.mulVec_sum,←Matrix.mulVec_sum,show (∑c:Ix,gamma c*ᵥA b c)=trace (A b) from rfl,
      ht,Matrix.mulVec_zero,Matrix.mulVec_zero]
  have E2(b:Ix):(∑c:Ix,metric a b • (gamma c*ᵥA b c))=0:=by
    rw [←smul_sum,show (∑c:Ix,gamma c*ᵥA b c)=trace (A b) from rfl,ht,smul_zero]
  have E3(b:Ix):(∑c:Ix,metric a c • (gamma b*ᵥA b c))=
      (eta a:ℂ) • (gamma b*ᵥA b a):=metric_sum a _
  have E4(b:Ix):(∑c:Ix,metric b c • (gamma a*ᵥA b c))=
      gamma a*ᵥ((eta b:ℂ) • A b b):=by rw [metric_sum,Matrix.mulVec_smul]
  have F(b:Ix):(∑c:Ix,gamma3 a b c*ᵥA b c)=
      (eta a:ℂ) • (gamma b*ᵥA b a)-gamma a*ᵥ((eta b:ℂ) • A b b):=by
    simp_rw [E,sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
    rw [E1,E2,E3,E4];simp
  unfold derivativeRS
  simp_rw [F,sum_sub_distrib,←smul_sum,←Matrix.mulVec_sum]
  rw [show (∑b:Ix,(eta b:ℂ) • A b b)=covDiv A from rfl,hd,Matrix.mulVec_zero]
  simp [diracVector]
theorem actual_RS_reduction(m:ℂ)(a:Ix)(ψ:VectorSpin)(A:Jet)
    (hψ:trace ψ=0)(hA:∀b:Ix,trace (A b)=0)(hd:covDiv A=0):
    originalRS m a ψ A=(eta a:ℂ) • (diracVector A a-m • ψ a):=by
  unfold originalRS
  rw [actual_derivative a A hA hd,actual_mass a ψ hψ]
  module
#print axioms actual_RS_reduction
end AdS5CFT4.Gauge.ThermalGravitino

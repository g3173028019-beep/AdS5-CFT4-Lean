import AdS5CFT4.SUSY.FiniteSchurRoot
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
/-! Literal Hermitian seed-plus-complement matrix in a measured
orthonormal frame. The secular equation is an actual complete
eigen-equation in its real isolated window. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def packet(a:ℝ)(c:I→ℝ)(b:I→ℂ):Matrix (Option I) (Option I) ℂ
  | none,none=>(a:ℂ)
  | none,some j=>star (b j)
  | some i,none=>b i
  | some i,some j=>if i=j then (c i:ℂ) else 0
def couplingWeight(b:I→ℂ)(i:I):ℝ:=Complex.normSq (b i)
def rootVec(c:I→ℝ)(b:I→ℂ)(x:ℝ):Option I→ℂ
  | none=>1
  | some i=>b i/((x:ℂ)-(c i:ℂ))

theorem actual_packet_Hermitian(a:ℝ)(c:I→ℝ)(b:I→ℂ):Matrix.IsHermitian (packet a c b):=by
  apply Matrix.ext
  intro i j
  cases i <;>cases j
  · simp [packet,Matrix.conjTranspose_apply]
  · simp [packet,Matrix.conjTranspose_apply]
  · simp [packet,Matrix.conjTranspose_apply]
  · rename_i i j
    by_cases E:i=j
    · subst j;simp [packet,Matrix.conjTranspose_apply]
    · simp [packet,Matrix.conjTranspose_apply,E,Ne.symm E]

lemma packet_none(a:ℝ)(c:I→ℝ)(b:I→ℂ)(v:Option I→ℂ):
    (packet a c b *ᵥ v) none=(a:ℂ)*v none+∑i,star (b i)*v (some i):=by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,packet]
lemma packet_some(a:ℝ)(c:I→ℝ)(b:I→ℂ)(v:Option I→ℂ)(i:I):
    (packet a c b *ᵥ v) (some i)=b i*v none+(c i:ℂ)*v (some i):=by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,packet,Finset.sum_ite_eq,mul_ite]

theorem actual_rootVec_eigen(a g x:ℝ)(hg:0<g)(c:I→ℝ)(b:I→ℂ)
    (hc:∀i,g≤|a-c i|)(hx:x∈window a g)(hfix:x=secular a c (couplingWeight b) x):
    packet a c b *ᵥ rootVec c b x=(x:ℂ) • rootVec c b x:=by
  funext i
  cases i with
  | none=>
    rw [packet_none]
    simp only [rootVec,Pi.smul_apply,smul_eq_mul,mul_one]
    calc
      _=(a:ℂ)+∑j,((couplingWeight b j:ℝ):ℂ)/((x:ℂ)-(c j:ℂ)):=by
        congr 1
        apply Finset.sum_congr rfl;intro j _
        rw [←mul_div_assoc,couplingWeight,Complex.normSq_eq_conj_mul_self,Complex.star_def]
      _=(secular a c (couplingWeight b) x:ℝ):=by
        simp [secular,shift,Complex.ofReal_sum]
      _=(x:ℂ):=by rw [←hfix]
  | some j=>
    rw [packet_some]
    simp only [rootVec,Pi.smul_apply,smul_eq_mul,mul_one]
    have H:x-c j≠0:=gap_denominator_ne a g x (c j) hg (hc j) hx
    have J:((x:ℂ)-(c j:ℂ))≠0:=by exact_mod_cast H
    field_simp [J];ring

theorem actual_packet_eigenvector_is_seed_multiple(a g x:ℝ)(hg:0<g)(c:I→ℝ)(b:I→ℂ)
    (hc:∀i,g≤|a-c i|)(hx:x∈window a g)(v:Option I→ℂ)
    (hv:packet a c b *ᵥ v=(x:ℂ) • v):
    v=v none • rootVec c b x:=by
  funext i
  cases i with
  | none=>simp [rootVec]
  | some j=>
    have H:=congrFun hv (some j)
    rw [packet_some] at H
    change b j*v none+(c j:ℂ)*v (some j)=(x:ℂ)*v (some j) at H
    have J:((x:ℂ)-(c j:ℂ))≠0:=by exact_mod_cast gap_denominator_ne a g x (c j) hg (hc j) hx
    change v (some j)=v none*(b j/((x:ℂ)-(c j:ℂ)))
    field_simp [J]
    linear_combination -H
theorem actual_packet_eigenvalue_secular(a g x:ℝ)(hg:0<g)(c:I→ℝ)(b:I→ℂ)
    (hc:∀i,g≤|a-c i|)(hx:x∈window a g)(v:Option I→ℂ)(hv:v≠0)
    (h:packet a c b *ᵥ v=(x:ℂ) • v):
    x=secular a c (couplingWeight b) x:=by
  have E:=actual_packet_eigenvector_is_seed_multiple a g x hg c b hc hx v h
  have H:v none≠0:=by
    intro J
    apply hv
    rw [E,J,zero_smul]
  have K:=congrFun h none
  rw [packet_none] at K
  change (a:ℂ)*v none+∑i,star (b i)*v (some i)=(x:ℂ)*v none at K
  have R:∀i:I,v (some i)=v none*(b i/((x:ℂ)-(c i:ℂ))):=fun i=>congrFun E (some i)
  rw [show (∑i,star (b i)*v (some i))=v none*∑i,((couplingWeight b i:ℝ):ℂ)/((x:ℂ)-(c i:ℂ)) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [R,couplingWeight,Complex.normSq_eq_conj_mul_self,Complex.star_def]
    ring] at K
  have L:(secular a c (couplingWeight b) x:ℝ)=(x:ℂ):=by
    apply mul_right_cancel₀ H
    simp [secular,shift,Complex.ofReal_sum,add_mul]
    simpa only [mul_comm] using K
  exact_mod_cast L.symm

#print axioms actual_packet_Hermitian
#print axioms actual_rootVec_eigen
#print axioms actual_packet_eigenvector_is_seed_multiple
#print axioms actual_packet_eigenvalue_secular
end AdS5CFT4.SUSY.FiniteSchur

import AdS5CFT4.Perturbative.SO6ScalarOperators
/-! # What the Ward input replaces in the remaining four-dimensional diagrams
Polarize the gauge-covariant scalar kinetic term before doing any momentum
integrals. Its genuine cubic AΦ∂Φ coefficient preserves each flavor,
so a gluon exchanged between two adjacent ordered scalar lines is diagonal.
The one-particle self-energy is scalar if it respects the continuous
SO(6) generators; this is derived on all six flavors, not a special
polarization or an assumption on the full two-site Hamiltonian. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open AdS5CFT4.Gauge AdS5CFT4.SUSY.Polarized Matrix
set_option linter.unusedSimpArgs false
open scoped BigOperators
variable {N:ℕ}
def kineticSlot (A:Colour N ℂ) (d y:F→Colour N ℂ):=∑i:F,pair (d i+bracket A (y i)) (d i+bracket A (y i))
theorem actual_slot (p:Chart ℂ) (A:Connection N ℂ) (μ:Space) (Y:F→Colour N ℂ):
    kineticSlot (A μ) (fun i=>entryD p μ (Y i)) Y=∑i:F,pair (cov p A μ (Y i)) (cov p A μ (Y i)):=rfl
theorem cubic_row (A:Colour N ℂ) (d y:F→Colour N ℂ):
    kineticSlot A d y-kineticSlot (-A) d y=4*∑i:F,pair (d i) (bracket A (y i)):=by
  unfold kineticSlot;rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  have Q:bracket (-A) (y i)= -bracket A (y i):=by unfold bracket;noncomm_ring
  rw [Q];simp only [pair,add_mul,mul_add,Matrix.trace_add,neg_mul,mul_neg,neg_neg,Matrix.trace_neg]
  rw [Matrix.trace_mul_comm (bracket A (y i)) (d i)];ring
theorem polar_cubic (A X Y:Colour N ℂ) (u v:Source):
    kineticSlot A (fun i=>u i • X) (fun i=>v i • Y)-kineticSlot (-A) (fun i=>u i • X) (fun i=>v i • Y)=
      4*dot6 u v*pair X (bracket A Y):=by
  rw [cubic_row];unfold dot6;rw [mul_assoc,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intro i _
  have Q:bracket A (v i • Y)=v i • bracket A Y:=by unfold bracket;simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  rw [Q];simp only [pair,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul];ring

def rot6 (i j:F):State:=Matrix.single i j 1-Matrix.single j i 1
def flavourWard (selfE:State):=∀i j:F,rot6 i j*selfE=selfE*rot6 i j
theorem self_energy_scalar (selfE:State) (W:flavourWard selfE):selfE=selfE 0 0 • (1:State):=by
  have diag (i:F):selfE i i=selfE 0 0:=by
    by_cases h:i=0;·simp [h]
    have Q:=congrFun (congrFun (W 0 i) 0) i
    simpa [rot6,sub_mul,mul_sub,Matrix.single_mul_apply_of_ne 1 i 0 (0:F) i (Ne.symm h) selfE,
      Matrix.mul_single_apply_of_ne 1 i 0 (0:F) i h selfE] using Q
  have off (i j:F) (d:i≠j):selfE i j=0:=by
    obtain ⟨k,K,L⟩:∃k:F,k≠i ∧ k≠j:=(show ∀i j:F,∃k:F,k≠i ∧ k≠j by decide) i j
    have Q:=congrFun (congrFun (W k i) k) j
    simpa [rot6,sub_mul,mul_sub,Matrix.single_mul_apply_of_ne 1 i k k j K selfE,
      Matrix.mul_single_apply_of_ne 1 k i k j (Ne.symm d) selfE,Matrix.mul_single_apply_of_ne 1 i k k j (Ne.symm L) selfE] using Q
  ext i j;by_cases E:i=j
  · subst j;simp [diag]
  · simp [Matrix.one_apply,E,off i j E]

/-- A regulated cubic gluon exchange plus the two one-particle self-energy
insertions. The three scalar coefficients may be arbitrary before applying
the two-site chiral Ward identity. No gauge or fermion integral is assumed
numerically. -/
def blindKernel (exchange left right:ℂ) (selfE:State) (T:State):State:=
    exchange • T+left • (selfE*T)+right • (T*selfE.transpose)
theorem planar_remainder (exchange left right:ℂ) (selfE:State) (W:flavourWard selfE) (T:State):
    blindKernel exchange left right selfE T=(exchange+(left+right)*selfE 0 0) • T:=by
  let s:=selfE 0 0;have D:selfE=s • (1:State):=self_energy_scalar selfE W
  unfold blindKernel;change _=(exchange+(left+right)*s) • T
  rw [D,Matrix.smul_mul,one_mul,Matrix.transpose_smul,transpose_one,Matrix.mul_smul,mul_one]
  ext i j;simp;ring
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.polar_cubic
#print axioms AdS5CFT4.Perturbative.SO6.planar_remainder

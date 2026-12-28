import AdS5CFT4.SUSY.ThermalTripleMeasure
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
/-! Actual finite cutoff trace, not a prescribed triple series.
The three equal Boltzmann factors are literal exp(-βH/3),
and the two real-time insertions are actual Heisenberg conjugations
by exp(±iHt). Expanding the genuine matrix product measures the
previously bounded cyclic complex energy amplitudes. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open BigOperators Matrix Finset NormedSpace Complex
open scoped Matrix.Norms.Operator
open AdS5CFT4.SUSY.ThermalLehmann (oscillation oscillation_add)

abbrev Cut(s:Finset ℕ):=Matrix (↥s) (↥s) ℂ

def energyCut(d:Data)(s:Finset ℕ):Cut s:=diagonal (fun i:↥s=>(d.energy i:ℂ))
def sourceCut(A:Source)(s:Finset ℕ):Cut s:=fun i j=>A i j

lemma actual_cut_exp(d:Data)(s:Finset ℕ)(q:ℂ):
    exp (q • energyCut d s)=diagonal (fun i:↥s=>Complex.exp (q*(d.energy i:ℂ))):=by
  have E:q • energyCut d s=diagonal (fun i:↥s=>q*(d.energy i:ℂ)):=by
    unfold energyCut
    ext i j
    by_cases J:i=j
    · subst j;simp
    · simp [Matrix.diagonal_apply,J]
  rw [E,Matrix.exp_diagonal]
  simp only [Pi.exp_def,←Complex.exp_eq_exp_ℂ]

def thermalCut(d:Data)(s:Finset ℕ):Cut s:=exp ((-(d.beta/3):ℝ) • energyCut d s)

lemma actual_thermal_cut(d:Data)(s:Finset ℕ):thermalCut d s=
    diagonal (fun i:↥s=>(Real.exp (-(d.beta/3)*d.energy i):ℂ)):=by
  unfold thermalCut
  have E:=actual_cut_exp d s ((-(d.beta/3):ℝ):ℂ)
  change exp ((-(d.beta/3):ℝ) • energyCut d s)=_ at E
  rw [E]
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  congr 1
  funext i
  rw [show -(↑d.beta/3)*(d.energy i:ℂ)=((-(d.beta/3)*d.energy i:ℝ):ℂ) by push_cast;ring,←Complex.ofReal_exp]

def timeCut(d:Data)(A:Source)(s:Finset ℕ)(t:ℝ):Cut s:=
  exp ((I*(t:ℂ)) • energyCut d s)*sourceCut A s*exp ((-I*(t:ℂ)) • energyCut d s)

lemma actual_time_cut(d:Data)(A:Source)(s:Finset ℕ)(t:ℝ)(i j:↥s):
    timeCut d A s t i j=A i j*oscillation (d.energy j-d.energy i) t:=by
  unfold timeCut
  rw [actual_cut_exp,actual_cut_exp,Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold sourceCut oscillation
  rw [mul_comm (Complex.exp _),mul_assoc,←Complex.exp_add]
  push_cast
  congr 2
  ring

lemma actual_thermal_time_entry(d:Data)(A:Source)(s:Finset ℕ)(t:ℝ)(i j:↥s):
    (thermalCut d s*timeCut d A s t) i j=
      (Real.exp (-(d.beta/3)*d.energy i):ℂ)*A i j*oscillation (d.energy j-d.energy i) t:=by
  rw [actual_thermal_cut,Matrix.diagonal_mul,actual_time_cut]
  ring

def literalTrace(d:Data)(s:Finset ℕ)(t u:ℝ):ℂ:=
  Matrix.trace ((thermalCut d s*timeCut d d.A s t)*
    (thermalCut d s*timeCut d d.B s u)*(thermalCut d s*timeCut d d.C s 0))

def physicalTrace(d:Data)(s:Finset ℕ)(t u:ℝ):ℂ:=literalTrace d s t u/(partition d:ℂ)

lemma actual_trace_term(d:Data)(s:Finset ℕ)(t u:ℝ)(i j k:↥s):
    (thermalCut d s*timeCut d d.A s t) i j*
    (thermalCut d s*timeCut d d.B s u) j k*
    (thermalCut d s*timeCut d d.C s 0) k i=
      cell d (i.val,j.val,k.val) t u*(partition d:ℂ):=by
  rw [actual_thermal_time_entry,actual_thermal_time_entry,actual_thermal_time_entry]
  unfold cell gap1 gap2
  rw [actual_weight_read]
  unfold cycle
  simp only [oscillation,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  have E:(Real.exp (-(d.beta/3)*d.energy i):ℂ)*
      (Real.exp (-(d.beta/3)*d.energy j):ℂ)*
      (Real.exp (-(d.beta/3)*d.energy k):ℂ)=
      (Real.exp (-(d.beta/3)*(d.energy i+d.energy j+d.energy k)):ℂ):=by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add]
    congr 2;ring
  rw [←E]
  have Z:(partition d:ℂ)≠0:=by exact_mod_cast (partition_pos d).ne'
  field_simp [Z] <;> ring

lemma trace_three{J:Type*}[Fintype J](X Y Z:Matrix J J ℂ):
    Matrix.trace (X*Y*Z)=∑i,∑j,∑k,X i j*Y j k*Z k i:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem actual_trace_read(d:Data)(s:Finset ℕ)(t u:ℝ):
    physicalTrace d s t u=∑p∈s ×ˢ (s ×ˢ s),cell d p t u:=by
  unfold physicalTrace literalTrace
  rw [trace_three]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  have A: (∑i:↥s,∑j:↥s,∑k:↥s,
      (thermalCut d s*timeCut d d.A s t) i j*
      (thermalCut d s*timeCut d d.B s u) j k*
      (thermalCut d s*timeCut d d.C s 0) k i)=
      (∑i:↥s,∑j:↥s,∑k:↥s,cell d (i.val,j.val,k.val) t u)*(partition d:ℂ):=by
    simp_rw [actual_trace_term]
    simp_rw [←Finset.sum_mul]
  rw [A]
  have Z:(partition d:ℂ)≠0:=by exact_mod_cast (partition_pos d).ne'
  rw [mul_div_cancel_right₀ _ Z]
  have S(i j:ℕ):∑k:↥s,cell d (i,j,k.val) t u=∑k∈s,cell d (i,j,k) t u:=
    (Finset.sum_subtype s (fun k=>Iff.rfl) (fun k=>cell d (i,j,k) t u)).symm
  simp_rw [S]
  have J(i:ℕ):∑j:↥s,∑k∈s,cell d (i,j.val,k) t u=∑j∈s,∑k∈s,cell d (i,j,k) t u:=
    (Finset.sum_subtype s (fun j=>Iff.rfl) (fun j=>∑k∈s,cell d (i,j,k) t u)).symm
  simp_rw [J]
  exact (Finset.sum_subtype s (fun i=>Iff.rfl) (fun i=>∑j∈s,∑k∈s,cell d (i,j,k) t u)).symm

#print axioms actual_cut_exp
#print axioms actual_trace_read
end AdS5CFT4.SUSY.ThermalTriple

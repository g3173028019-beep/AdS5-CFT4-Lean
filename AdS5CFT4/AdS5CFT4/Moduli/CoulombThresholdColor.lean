import AdS5CFT4.Moduli.CoulombMultiPhotonPairs
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual canonical color normalization of the gauge-invariant
quadratic scalar operator on the separated Coulomb branch.
A charged complex spectator W_ab occupies a Hermitian off-diagonal
pair X_ab=W_ab/√2, X_ba=conj(W_ab)/√2. The full trace includes
the Cartan term as well: no gauge-noninvariant single W is claimed
as an asymptotic neutral operator. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open MultiPhoton Matrix Finset Complex
open scoped BigOperators ComplexConjugate
def rootMatrix{N:ℕ}(r:RootPair N)(w:ℂ):Color N:=
 Matrix.single r.1.1 r.1.2 (w/(Real.sqrt 2:ℂ))+
 Matrix.single r.1.2 r.1.1 (conj w/(Real.sqrt 2:ℂ))
def scalarField{N:ℕ}(d:Fin N→ℝ)(w:RootPair N→ℂ):Color N:=
 Matrix.diagonal (fun i=>(d i:ℂ)) + ∑r,rootMatrix r (w r)
lemma trace_units{N:ℕ}(a b c d:Fin N)(v w:ℂ):
 (Matrix.single a b v*Matrix.single c d w).trace=if b=c ∧ a=d then v*w else 0:=by
 rw [Matrix.trace_single_mul]
 by_cases h:b=c <;>by_cases e:a=d <;>simp [Matrix.single_apply,smul_eq_mul,ite_and,h,e,eq_comm]
lemma ordered_same{N:ℕ}(r s:RootPair N):
 (r.1.1=s.1.1 ∧ r.1.2=s.1.2)↔r=s:=by
 constructor
 · rintro ⟨a,b⟩
   exact Subtype.ext (Prod.ext a b)
 · rintro rfl
   exact ⟨rfl,rfl⟩
lemma ordered_not_reverse{N:ℕ}(r s:RootPair N):
 ¬(r.1.1=s.1.2 ∧ r.1.2=s.1.1):=by
 rintro ⟨a,b⟩
 have R:=r.property
 have S:=s.property
 rw [a,b] at R
 exact lt_asymm R S
theorem root_trace_pair{N:ℕ}(r s:RootPair N)(v w:ℂ):
 (rootMatrix r v*rootMatrix s w).trace=
 if r=s then (v*conj w+conj v*w)/2 else 0:=by
 have same:=ordered_same r s
 have reverse:=ordered_not_reverse r s
 have R:¬(r.1.2=s.1.1 ∧ r.1.1=s.1.2):=by rintro ⟨a,b⟩;exact reverse ⟨b,a⟩
 have S:(r.1.2=s.1.2 ∧ r.1.1=s.1.1)↔r=s:=by
  rw [and_comm,same]
 unfold rootMatrix
 simp only [Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,trace_units,R,reverse,if_false,zero_add,add_zero,same,S]
 by_cases h:r=s
 · simp [h]
   have Q:((Real.sqrt 2:ℝ):ℂ)^2=2:=by rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
   have P:((Real.sqrt 2:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'
   field_simp [P] 
   linear_combination -(v*conj w+conj v*w)*Q
 · simp [h]
theorem root_trace_square{N:ℕ}(r:RootPair N)(w:ℂ):
 (rootMatrix r w*rootMatrix r w).trace=(‖w‖^2:ℝ):=by
 rw [root_trace_pair,if_pos rfl,mul_comm (conj w) w,Complex.mul_conj']
 push_cast
 ring
lemma diag_trace_root{N:ℕ}(d:Fin N→ℂ)(r:RootPair N)(w:ℂ):
 (Matrix.diagonal d*rootMatrix r w).trace=0:=by
 unfold rootMatrix
 rw [Matrix.mul_add,Matrix.trace_add,Matrix.trace_mul_single,Matrix.trace_mul_single]
 simp [Matrix.diagonal_apply,r.property.ne,r.property.ne.symm]
theorem actual_off_trace{N:ℕ}(w:RootPair N→ℂ):
 ((∑r:RootPair N,rootMatrix r (w r))*(∑s:RootPair N,rootMatrix s (w s))).trace=
 ∑r:RootPair N,(‖w r‖^2:ℝ):=by
 rw [sum_mul]
 simp_rw [mul_sum,Matrix.trace_sum,root_trace_pair]
 simp only [Finset.sum_ite_eq,mem_univ,ite_true]
 push_cast
 apply sum_congr rfl
 intro r _
 rw [mul_comm (conj (w r)) (w r),Complex.mul_conj']
 ring
theorem actual_scalar_trace{N:ℕ}(d:Fin N→ℝ)(w:RootPair N→ℂ):
 (scalarField d w*scalarField d w).trace=
 ∑i:Fin N,(d i:ℂ)^2+∑r:RootPair N,(‖w r‖^2:ℝ):=by
 unfold scalarField
 simp only [Matrix.add_mul,Matrix.mul_add,Matrix.trace_add]
 rw [Matrix.trace_mul_comm (∑r:RootPair N,rootMatrix r (w r)) (Matrix.diagonal fun i=> (d i:ℂ))]
 have D:((Matrix.diagonal fun i:Fin N=>(d i:ℂ))*(Matrix.diagonal fun i=>(d i:ℂ))).trace=
   ∑i:Fin N,(d i:ℂ)^2:=by
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [pow_two]
 have E:((Matrix.diagonal fun i:Fin N=>(d i:ℂ))*(∑r:RootPair N,rootMatrix r (w r))).trace=0:=by
  rw [mul_sum,Matrix.trace_sum]
  simp_rw [diag_trace_root]
  simp
 rw [D,E,actual_off_trace]
 ring
theorem root_hermitian{N:ℕ}(r:RootPair N)(w:ℂ):(rootMatrix r w).IsHermitian:=by
 unfold Matrix.IsHermitian rootMatrix
 rw [Matrix.conjTranspose_add,Matrix.conjTranspose_single,Matrix.conjTranspose_single]
 simp [star_div₀,Complex.star_def,add_comm]
theorem actual_scalar_hermitian{N:ℕ}(d:Fin N→ℝ)(w:RootPair N→ℂ):(scalarField d w).IsHermitian:=by
 unfold Matrix.IsHermitian scalarField
 rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sum]
 have H(r:RootPair N):(rootMatrix r (w r))ᴴ=rootMatrix r (w r):=root_hermitian r (w r)
 simp_rw [H]
 congr 1
 ext i j
 by_cases h:i=j <;>simp [Matrix.diagonal_apply,h,eq_comm]
#print axioms root_trace_square
#print axioms actual_scalar_trace
end AdS5CFT4.Moduli.CoulombThreshold

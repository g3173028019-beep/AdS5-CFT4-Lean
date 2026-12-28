import AdS5CFT4.Moduli.CoulombNonAbelianExample
import AdS5CFT4.Moduli.CoulombBlockTruncation
/-! The same finite 2+1 example in the actual compact color real
form, rather than a complex one-sided eigenvector. The negative
quadratic density is measured on a real anti-Hermitian off-block
perturbation. The original noncommuting light block is off-shell.
-/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.NonAbelian
open Matrix Gauge Complex Finset
open scoped Matrix BigOperators

def modeLower(j:Label):Rect 1 2 ℂ:= -(mode j)ᴴ
theorem actual_heavy_compact(e:Fin 2⊕Fin 1≃Fin (2+1))(j:Label):
    (heavy e mode modeLower j)ᴴ= -heavy e mode modeLower j:=by
  ext i k
  unfold heavy od lift
  change star (fromBlocks 0 (mode j) (modeLower j) 0 (e.symm k) (e.symm i))=
    -(fromBlocks 0 (mode j) (modeLower j) 0 (e.symm i) (e.symm k))
  cases e.symm i <;>cases e.symm k <;>simp [Matrix.fromBlocks,modeLower,Matrix.conjTranspose_apply]

theorem constant_der_lower(p:Rect 1 2 ℂ)(j:Label):rectBaseD constants j p=0:=by cases j <;>ext i k <;>rfl

theorem actual_reverse_coupled(a:ℝ)(j:Label)(W:Rect 1 2 ℂ):
    rectCoupled constants single (stack a) j W= -(W*stack a j):=by
  rw [rectCoupled,constant_der_lower,zero_add,rectAdj];simp [single,Matrix.zero_mul]
set_option maxHeartbeats 500000 in
theorem actual_reverse_spin_direction(a:ℝ)(j:Label):
    rectSpinBox constants single (stack a) modeLower j=(2*(a:ℂ)^2) • modeLower j:=by
  unfold rectSpinBox
  simp_rw [actual_reverse_coupled,constant_curvature,single_curvature,rectAdj,Matrix.zero_mul,zero_sub,bracket]
  cases j <;> rename_i j <;>fin_cases j <;>
    ext i k <;>fin_cases i <;>fin_cases k <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,stack,X,Y,mode,modeLower,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,two_smul,Matrix.add_apply,Matrix.conjTranspose_apply] <;>
    ring_nf <;>norm_num [Complex.I_sq] <;>ring

theorem all_divergences_zero(e:Fin 2⊕Fin 1≃Fin (2+1))(a:ℝ)(i j:Label):
    divTerm constants (light e (stack a) single) (heavy e mode modeLower) i j=0:=by
  cases i <;>cases j <;>simp [divTerm,baseD,constants]

set_option maxHeartbeats 500000 in
theorem compact_hessian_value(e:Fin 2⊕Fin 1≃Fin (2+1))(a:ℝ):
    Q4 constants (light e (stack a) single) (heavy e mode modeLower)= -(16*(a:ℂ)^2):=by
  rw [full_vector_hessian]
  simp_rw [all_divergences_zero,actual_block_vector,actual_negative_spin_direction,actual_reverse_spin_direction]
  simp only [heavy,pair,od_od,trace_bd,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,mode,modeLower,Matrix.trace,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.neg_apply,Complex.I_sq] <;>ring

theorem compact_negative_hessian(e:Fin 2⊕Fin 1≃Fin (2+1)){a:ℝ}(an:a≠0):
    (Q4 constants (light e (stack a) single) (heavy e mode modeLower)).re<0:=by
  rw [compact_hessian_value,show -(16*(a:ℂ)^2)=((-16*a^2:ℝ):ℂ) by push_cast;ring,Complex.ofReal_re]
  nlinarith [sq_pos_of_ne_zero an]

set_option maxHeartbeats 500000 in
theorem actual_light_nonstationary(a:ℝ):
    euler constants (fun _=>1) (stack a) (.inr 0)= -(4*(a:ℂ)^2) • stack a (.inr 0):=by
  unfold euler
  simp only [one_smul,constant_curvature]
  have d(i:Label)(P:Colour 2 ℂ):slotD constants i P=0:=by cases i <;>ext i j <;>rfl
  simp_rw [coupled,d,zero_add,bracket]
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,stack,X,Y,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul] <;>ring_nf <;>norm_num [Complex.I_sq] <;>ring

theorem nonzero_light_eom {a:ℝ}(an:a≠0):euler constants (fun _=>1) (stack a) (.inr 0)≠0:=by
  rw [actual_light_nonstationary]
  intro h
  have eq:=congrArg (fun X:Colour 2 ℂ=>X 0 1) h
  norm_num [stack,X,Matrix.smul_apply,smul_eq_mul] at eq
  simpa [an] using eq
#print axioms actual_heavy_compact
#print axioms compact_negative_hessian
#print axioms actual_light_nonstationary
#print axioms nonzero_light_eom
end AdS5CFT4.Moduli.CoulombBlock.NonAbelian

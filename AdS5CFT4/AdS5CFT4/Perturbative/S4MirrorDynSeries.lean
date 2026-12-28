import AdS5CFT4.Perturbative.S4MirrorDynDifferences
import AdS5CFT4.Perturbative.S4MirrorDynLocalResidues
import AdS5CFT4.Perturbative.S4MirrorDynSeriesBound
/-! The actual full dynamical-pole tower at spin four.
Use the verified plus-root trace and reflected minus family; at Q=1
there is no second (real apparent) family. The summed coefficients
become a second finite difference plus a first difference, including
the exact Q=1 boundary. The physical ordered sum Q=1,2,... tends to
zero, not an assumption of termwise cancellation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Real Finset Filter
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem H_real(q:ℝ):dynH q=(realH q:ℂ):=by unfold dynH realH denH denG;push_cast;ring
theorem J_real(q:ℝ):dynJ q=(Fr (q+1):ℂ):=by
  have E:denB (q:ℂ)=(Ar (q+1):ℂ):=by unfold denB Ar;push_cast;ring
  unfold dynJ
  rw [E]
  unfold Fr term
  push_cast
  ring
def allDyn(n:ℕ):ℂ:=(∑i:Fin 4,plusRes ((n:ℂ)+1) (root4 i))+
  if n=0 then 0 else ∑i:Fin 4,minusRes ((n:ℝ)+1) i
theorem actual_dyn_coefficient(n:ℕ):allDyn n=I*(dynDelta n:ℂ):=by
  unfold allDyn
  have E:((n:ℝ)+1)≠0:=by positivity
  have F:((n:ℝ)+1)≠ -1:=by intro H;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have A:=plus_trace_difference ((n:ℝ)+1) E F
  push_cast at A
  rw [A]
  by_cases N:n=0
  · subst n
    rw [if_pos rfl,add_zero]
    norm_num [dynDelta]
    have H2:dynH (2:ℂ)=(realH 2:ℂ):=by convert H_real (2:ℝ) using 1 <;>norm_num
    have H1:dynH (1:ℂ)=(realH 1:ℂ):=by convert H_real (1:ℝ) using 1 <;>norm_num
    have J1:dynJ (1:ℂ)=(Fr 2:ℂ):=by convert J_real (1:ℝ) using 1 <;>norm_num
    rw [H2,H1,J1,H_zero,H_one,J_zero]
    push_cast
    ring
  · rw [if_neg N]
    have Z:0<(n:ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero N)
    have B:=plus_trace_difference (-((n:ℝ)+1)) (by linarith) (by linarith)
    push_cast at B
    simp only [minusRes]
    push_cast
    rw [←map_sum,B]
    rw [show -((n:ℂ)+1)+1= -(n:ℂ) by ring,H_odd,H_odd,J_reflect,
      show (n:ℂ)+1-1=(n:ℂ) by ring]
    -- Cast each real trace before conjugating.
    rw [show (n:ℂ)+1+1=(n:ℂ)+2 by ring]
    have h0:=H_real (n:ℝ)
    have h1:=H_real ((n:ℝ)+1)
    have h2:=H_real ((n:ℝ)+2)
    have j0:=J_real (n:ℝ)
    have j1:=J_real ((n:ℝ)+1)
    push_cast at h0 h1 h2 j0 j1
    rw [h0,h1,h2,j0,j1]
    simp only [map_mul,map_sub,map_add,map_neg,Complex.conj_ofReal,Complex.conj_I]
    unfold dynDelta
    push_cast
    ring
theorem all_dynamical_cancel:Tendsto (fun k:ℕ=>∑n∈range k,allDyn n) atTop (𝓝 0):=by
  simp_rw [actual_dyn_coefficient,←mul_sum,←Complex.ofReal_sum]
  have A:=Complex.continuous_ofReal.continuousAt.tendsto.comp dynDelta_lim
  simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero] using A.const_mul I
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.all_dynamical_cancel

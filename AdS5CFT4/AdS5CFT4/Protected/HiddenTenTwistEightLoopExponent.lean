import AdS5CFT4.Protected.HiddenTenTwistEightLoopSpectral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
/-! Real leading radial OPE character with the actual three
tree-shifted primary powers, ε=1/c; higher-order dimensions/
OPE shifts and descendant block dependence are not included.
Its maximal logarithm at each perturbative order is the
corresponding finite spectral moment. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.EightLoop
open Finset
def moment(p q:Fin 3)(j:ℕ):ℝ:=∑a,weight p q a*energies a^j
def derivativeMode(p q:Fin 3)(L:ℝ)(j:ℕ)(e:ℝ):ℝ:=
 ∑a,weight p q a*(energies a*L)^j*Real.exp (e*(energies a*L))
def radial(p q:Fin 3)(L e:ℝ):ℝ:=derivativeMode p q L 0 e

theorem mode_derivative(p q:Fin 3)(L:ℝ)(j:ℕ)(e:ℝ):
 HasDerivAt (derivativeMode p q L j) (derivativeMode p q L (j+1) e) e:=by
 unfold derivativeMode
 refine HasDerivAt.fun_sum fun a _=>?_ 
 have H:=((hasDerivAt_id e).mul_const (energies a*L)).exp.const_mul
    (weight p q a*(energies a*L)^j)
 convert H using 1 <;>simp [pow_succ] <;>ring

theorem all_actual_derivatives(p q:Fin 3)(L:ℝ)(j:ℕ):
 iteratedDeriv j (radial p q L)=derivativeMode p q L j:=by
 induction j with
 | zero=>rw [iteratedDeriv_zero];rfl
 | succ j ih=>
   rw [iteratedDeriv_succ,ih]
   funext e;exact (mode_derivative p q L j e).deriv

theorem zero_jet(p q:Fin 3)(L:ℝ)(j:ℕ):
 iteratedDeriv j (radial p q L) 0=L^j*moment p q j:=by
 rw [all_actual_derivatives]
 unfold derivativeMode moment
 simp only [zero_mul,Real.exp_zero,mul_one,mul_pow,mul_sum]
 apply sum_congr rfl;intro a _;ring

theorem tree_jet(p q:Fin 3)(L:ℝ):
 radial p q L 0=gram p q ∧
 deriv (radial p q L) 0=L*tree p q ∧
 iteratedDeriv 2 (radial p q L) 0/2=L^2*cut p q:=by
 have h0:=zero_jet p q L 0
 have h1:=zero_jet p q L 1
 have h2:=zero_jet p q L 2
 refine ⟨?_,?_,?_⟩
 · simpa [moment,independently_gram] using h0
 · simpa [moment,independently_tree] using h1
 · rw [h2,moment,mul_div_assoc]
   have H:=independently_loop p q
   rw [←Finset.sum_div] at H
   rw [H]

#print axioms all_actual_derivatives
#print axioms tree_jet
end AdS5CFT4.Protected.HiddenTen.EightLoop

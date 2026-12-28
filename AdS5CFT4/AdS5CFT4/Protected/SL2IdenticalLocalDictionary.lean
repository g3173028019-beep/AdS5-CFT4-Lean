import AdS5CFT4.Protected.SL2IdenticalSpinNormalizedOPE
import AdS5CFT4.Perturbative.SL2TraceJets

/-! Identify the measured even-spin derivative weight with the
independent physical SL(2) cyclic two-site local primary, not the
neutral complex-scalar current with interaction mixing. The real
polynomial matrix jet gives the exact factorial conversion between
the divided light-ray letters and ordinary local derivatives.
The independent standard one-loop light-ray kernel is a physical
planar input; this does not prove the full finite-coupling spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Identical
open Matrix Polynomial Finset HighSpin
open AdS5CFT4.Perturbative.SL2
open scoped BigOperators

def localCoeff(m k:ℕ):ℝ:=(-1:ℝ)^k*((2*m).choose k:ℝ)^2
lemma local_coeff_read(m k:ℕ):(localCoeff m k:ℂ)=coef (2*m) k:=by unfold localCoeff coef;push_cast;rfl

lemma coefficient_conversion(m k:ℕ)(hk:k≤2*m):
 ((2*m).factorial:ℝ)*weight (2*m) k/((k.factorial:ℝ)*((2*m-k).factorial:ℝ))=localCoeff m k:=by
 have E:((2*m).choose k:ℝ)*(k.factorial:ℝ)*((2*m-k).factorial:ℝ)=((2*m).factorial:ℝ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
 have H:(-1:ℝ)^(2*m-k)*(-1:ℝ)^k=1:=by rw [←pow_add,show 2*m-k+k=2*m by omega,pow_mul];norm_num
 have J:(-1:ℝ)^k*(-1:ℝ)^k=1:=by rw [←pow_add,←two_mul,pow_mul];norm_num
 have Z:(-1:ℝ)^k≠0:=pow_ne_zero _ (by norm_num)
 have S:(-1:ℝ)^(2*m-k)=(-1:ℝ)^k:=mul_right_cancel₀ Z (H.trans J.symm)
 rw [weight,localCoeff,S,←E]
 field_simp [show (k.factorial:ℝ)≠0 by positivity,show ((2*m-k).factorial:ℝ)≠0 by positivity]

variable {ι:Type*}[Fintype ι][DecidableEq ι]
def rawJet(Z:Matrix ι ι ℝ[X])(k:ℕ):Matrix ι ι ℝ:=fun i j=>(derivative^[k] (Z i j)).eval 0
lemma jet_factor(Z:Matrix ι ι ℝ[X])(k:ℕ):
 AdS5CFT4.Perturbative.SL2.jet Z k=((k.factorial:ℝ)⁻¹) • rawJet Z k:=by
 ext i j
 rw [divided_jet,Matrix.smul_apply]
 simp only [rawJet,smul_eq_mul];ring

theorem exact_local_SL2_primary(Z:Matrix ι ι ℝ[X])(m:ℕ):
 ((2*m).factorial:ℝ)*localTrace Z (2*m)=
 ∑k∈range (2*m+1),localCoeff m k*Matrix.trace (rawJet Z k*rawJet Z (2*m-k)):=by
 unfold localTrace
 rw [mul_sum]
 apply sum_congr rfl;intro k hk
 rw [jet_factor,jet_factor,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul]
 simp only [smul_eq_mul]
 have E:=coefficient_conversion m k (Nat.le_of_lt_succ (mem_range.mp hk))
 rw [div_eq_mul_inv,_root_.mul_inv_rev] at E
 linear_combination (norm:=ring_nf) E*Matrix.trace (rawJet Z k*rawJet Z (2*m-k))

theorem selected_one_loop_primary(m:ℕ)(lam x y:ℝ):
 (lam/(8*Real.pi^2))*periodicKernel (cyclicPrimary (2*m)) x y=
 oneLoop lam (2*m)*cyclicPrimary (2*m) x y:=by
 have E:cyclicPrimary (2*m)=primary (2*m):=by funext x y;exact cyclic_even m x y
 rw [E,twist_two,oneLoop]
 ring

#print axioms exact_local_SL2_primary
#print axioms selected_one_loop_primary
end AdS5CFT4.Protected.HighSpin.Identical

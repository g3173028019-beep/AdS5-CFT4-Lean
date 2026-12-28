import AdS5CFT4.Perturbative.QSCHahnOrderedRoots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Actual monic Baxter polynomial and root-variation basis.
Deleting a single real simple root gives the cardinal interpolation
functions; the derivative of the actual monic Q polynomial is the sum
of these functions. No determinant/normalization input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Polynomial
open scoped BigOperators

def rootC (n:ℕ)(i:Fin n):ℂ:=((rootOrder n i:ℝ):ℂ)
def mQ(n:ℕ)(z:ℂ):ℂ:=∏i:Fin n,(z-rootC n i)
def omitQ(n:ℕ)(i:Fin n)(z:ℂ):ℂ:=∏j∈univ.erase i,(z-rootC n j)
def qJet(n:ℕ)(z:ℂ):ℂ:=∑i:Fin n,omitQ n i z

theorem rootC_inj(n:ℕ):Function.Injective (rootC n):=by
  intro i j H
  apply (rootOrder n).injective
  unfold rootC at H
  exact_mod_cast H

theorem rootC_real(n:ℕ)(i:Fin n):(rootC n i).im=0:=by simp [rootC]

theorem mQ_factor(n:ℕ)(i:Fin n)(z:ℂ):mQ n z=(z-rootC n i)*omitQ n i z:=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem mQ_root(n:ℕ)(i:Fin n):mQ n (rootC n i)=0:=by rw [mQ_factor n i,sub_self,zero_mul]

theorem omitQ_diag_ne(n:ℕ)(i:Fin n):omitQ n i (rootC n i)≠0:=by
  apply prod_ne_zero_iff.mpr
  intro j H
  exact sub_ne_zero.mpr (fun E=>(ne_of_mem_erase H) ((rootC_inj n) E).symm)

theorem omitQ_off(n:ℕ){i j:Fin n}(H:i≠j):omitQ n j (rootC n i)=0:=by
  apply prod_eq_zero (s:=univ.erase j) (i:=i)
  · simp [H]
  · ring

theorem mQ_baxter(n:ℕ)(z:ℂ):
    (z+I/2)^2*mQ n (z+I)+(z-I/2)^2*mQ n (z-I)=
    (2*z^2-(n:ℂ)*(n+1:ℂ)-1/2)*mQ n z:=by
  have H:=actual_baxter n z
  simp only [q_ordered_product] at H
  change (z+I/2)^2*(jacScale n*mQ n (z+I))+(z-I/2)^2*(jacScale n*mQ n (z-I))=
    (2*z^2-(n:ℂ)*(n+1:ℂ)-1/2)*(jacScale n*mQ n z) at H
  have E:jacScale n*((z+I/2)^2*mQ n (z+I)+(z-I/2)^2*mQ n (z-I))=
      jacScale n*((2*z^2-(n:ℂ)*(n+1:ℂ)-1/2)*mQ n z):=by
    linear_combination H
  exact mul_left_cancel₀ (jacScale_ne n) E

theorem mQ_jet(n:ℕ)(z:ℂ):HasDerivAt (mQ n) (qJet n z) z:=by
  let p:Polynomial ℂ:=∏i:Fin n,(X-C (rootC n i))
  have H:=p.hasDerivAt z
  convert H using 1
  · ext w
    simp [mQ,p,Polynomial.eval_prod]
  · simp [p,Polynomial.derivative_prod_finset,qJet,omitQ]
    change _=(Polynomial.evalRingHom z) (∑i:Fin n,∏j∈univ.erase i,(X-C (rootC n j)))
    rw [map_sum]
    refine sum_congr rfl fun i _=>?_
    change _=(∏j∈univ.erase i,(X-C (rootC n j))).eval z
    simp [Polynomial.eval_prod]

theorem qJet_root(n:ℕ)(i:Fin n):qJet n (rootC n i)=omitQ n i (rootC n i):=by
  classical
  apply sum_eq_single i
  · intro j _ H
    exact omitQ_off n (Ne.symm H)
  · simp

theorem mQ_nonreal_ne(n:ℕ){z:ℂ}(H:z.im≠0):mQ n z≠0:=by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro E
  rw [E,rootC_real] at H
  exact H rfl

theorem omitQ_quotient(n:ℕ)(i:Fin n){z:ℂ}(H:z.im≠0):
    omitQ n i z=mQ n z/(z-rootC n i):=by
  have N:z-rootC n i≠0:=by
    intro E
    rw [sub_eq_zero.mp E,rootC_real] at H
    exact H rfl
  rw [mQ_factor n i,eq_div_iff N]
  ring

theorem qJet_log(n:ℕ){z:ℂ}(H:z.im≠0):
    qJet n z=mQ n z*(∑j:Fin n,(z-rootC n j)⁻¹):=by
  unfold qJet
  rw [mul_sum]
  exact sum_congr rfl fun i _=>by rw [omitQ_quotient n i H,div_eq_mul_inv]
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.mQ_baxter
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.mQ_jet
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.qJet_log

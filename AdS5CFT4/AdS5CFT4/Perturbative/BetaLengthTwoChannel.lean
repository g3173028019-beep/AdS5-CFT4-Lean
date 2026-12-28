import AdS5CFT4.Perturbative.BetaCenterProjection
import AdS5CFT4.Localization.BetaSuperpotential

/-! # Actual length-two s-channel prewrapping color contraction

The external operator Tr(XY) on the traceless color slice has two physical
propagators. Summing the external trace indices joins the two internal
matrices as P(E_ij), P(E_ji). This is the literal finite-color Wick covariance,
not a formal long-chain adjacent permutation acting on a length-two word.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaFinite
open Matrix Finset
open AdjointBox (M K)
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {N : ℕ}

def mproj (X : M N) : M N := X - (X.trace/(N:ℂ)) • (1:M N)
def unit (i j : Fin N) : M N := Matrix.single i j 1

theorem projected_unit (i j : Fin N) (a b : Fin N) :
    mproj (unit i j) a b =
      (if i=a ∧ j=b then 1 else 0) -
        (if i=j ∧ a=b then 1/(N:ℂ) else 0) := by
  by_cases ij : i=j <;> by_cases ab : a=b <;>
    simp [mproj,unit,Matrix.trace_single_eq_of_ne,Matrix.one_apply,Matrix.single_apply,ij,ab]

theorem unit_product_diag (i j : Fin N) :
    unit i j * unit j i=unit i i := by simp [unit]

theorem proj_product (i j : Fin N) :
    mproj (unit i j)*mproj (unit j i) =
      unit i i - (if i=j then (2/(N:ℂ)) • unit i i else 0) +
        (if i=j then (1/(N:ℂ)^2) • (1:M N) else 0) := by
  by_cases h : i=j
  · subst j
    simp only [mproj,unit,Matrix.trace_single_eq_same,ite_true,sub_mul,mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      Matrix.single_mul_single_same,mul_one,smul_smul]
    ext a b
    by_cases E : i=a ∧ i=b
    · have ab : a=b := E.1.symm.trans E.2
      simp [Matrix.single_apply,E,ab,Matrix.smul_apply,smul_eq_mul,←mul_assoc]
      ring
    · simp [Matrix.single_apply,E,Matrix.smul_apply,smul_eq_mul,←mul_assoc] <;> ring <;> simp
  · have g : j≠i:=Ne.symm h
    simp [mproj,unit,h,g]

theorem identity_sum (N : ℕ) : (∑ i : Fin N,unit i i)=(1:M N) := by
  ext a b
  by_cases h : a=b <;> simp [unit,Matrix.single_apply,Matrix.one_apply,h]

theorem joined_pair (hN : 0<N) :
    (∑ i : Fin N,∑ j : Fin N,mproj (unit i j)*mproj (unit j i)) =
      ((N:ℂ)-1/(N:ℂ)) • (1:M N) := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have H (i : Fin N) : (∑ j : Fin N,mproj (unit i j)*mproj (unit j i)) =
      (N:ℂ) • unit i i-(2/(N:ℂ)) • unit i i +(1/(N:ℂ)^2) • (1:M N) := by
    simp [proj_product,sum_add_distrib,sum_sub_distrib,←Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [H]
  simp only [sum_add_distrib,sum_sub_distrib,←Finset.smul_sum,identity_sum,sum_const,
    card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring


def twoSiteSource (q : ℂ) : M N :=
  ∑ i : Fin N,∑ j : Fin N,
    AdS5CFT4.Localization.BetaSuperpotential.FZ q (mproj (unit i j)) (mproj (unit j i))

theorem exact_s_channel (q : ℂ) (hN : 0<N) :
    twoSiteSource (N:=N) q = ((1-q)*((N:ℂ)-1/(N:ℂ))) • (1:M N) := by
  unfold twoSiteSource AdS5CFT4.Localization.BetaSuperpotential.FZ
  simp only [sum_sub_distrib,←Finset.smul_sum]
  rw [Finset.sum_comm (f:=fun i j : Fin N=>mproj (unit j i)*mproj (unit i j)),
    joined_pair hN,smul_smul,←sub_smul]
  congr 1
  ring

theorem mproj_scalar (hN : 0<N) (c : ℂ) : mproj (c • (1:M N))=0 := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  simp [mproj,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,hn]

theorem exact_prewrapping (q : ℂ) (hN : 0<N) : mproj (twoSiteSource (N:=N) q)=0 := by
  rw [exact_s_channel q hN,mproj_scalar hN]

#print axioms projected_unit
#print axioms joined_pair
#print axioms exact_prewrapping
end AdS5CFT4.Perturbative.BetaFinite

import AdS5CFT4.Localization.DefectTopGram
import Mathlib.Topology.Instances.Matrix
/-! # Actual moving Gram subtraction and all fixed-degree limits
The inverse lower Gram is continuous only at the positive definite
endpoint. Finite coefficient sums then control norms and three-point
insertions of the moving orthogonal operators themselves, not just
fixed test polynomials. -/
open Polynomial Finset Matrix Filter Real
open scoped Topology Matrix
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

theorem gram_limit{α:Type*}{l:Filter α}(F:α→Functional)(G:Functional)
    (H:∀p:ℝ[X],Tendsto (fun t↦F t p) l (𝓝 (G p)))(n:ℕ):
    Tendsto (fun t↦gram (F t) n) l (𝓝 (gram G n)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact H _

theorem coefficients_limit{α:Type*}{l:Filter α}(F:α→Functional)(G:Functional)(P:Positive G)
    (H:∀p:ℝ[X],Tendsto (fun t↦F t p) l (𝓝 (G p)))(n:ℕ)(i:Fin n):
    Tendsto (fun t↦coefficients (F t) n i) l (𝓝 (coefficients G n i)):=by
  have A:ContinuousAt Inv.inv (gram G n):=
    continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse:ℝ→ℝ)=Inv.inv from funext (fun x↦Ring.inverse_eq_inv x)]
      exact continuousAt_inv₀ (gram_det_ne G P n))
  have B:=A.tendsto.comp (gram_limit F G H n)
  unfold coefficients
  simp_rw [Matrix.mulVec_apply_eq_sum]
  apply tendsto_finsetSum
  intro j _
  have D:Tendsto (fun t↦((gram (F t) n)⁻¹) i j) l (𝓝 (((gram G n)⁻¹) i j)):=by
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp B i)) j
  exact D.mul (H _)

def fullCoeff(F:Functional)(n:ℕ)(i:Fin (n+1)):ℝ:=
  if H:i.val<n then -(coefficients F n ⟨i.val,H⟩) else 1

theorem full_coeff_val(F:Functional)(n:ℕ)(i:Fin (n+1)):
    (primary F n).coeff i.val=fullCoeff F n i:=by
  unfold fullCoeff primary
  split_ifs with H
  · rw [coeff_sub,coeff_X_pow,if_neg (by omega),low_coeff (coefficients F n) ⟨i.val,H⟩]
    ring
  · have J:i.val=n:=by omega
    rw [J,coeff_sub,coeff_X_pow_self,low_coeff_high _ le_rfl,sub_zero]
theorem primary_expand(F:Functional)(n:ℕ):
    primary F n=∑i:Fin (n+1),fullCoeff F n i•X^i.val:=by
  have E:primary F n=∑i:Fin (n+1),C ((primary F n).coeff i.val)*X^i.val:=by
    rw [Fin.sum_univ_eq_sum_range (fun k:ℕ↦C ((primary F n).coeff k)*X^k) (n+1)]
    exact (primary F n).as_sum_range_C_mul_X_pow' (by rw [primary_degree];omega)
  rw [E]
  simp_rw [show ∀i:Fin (n+1),(primary F n).coeff i.val=fullCoeff F n i from full_coeff_val F n,
    ←Polynomial.smul_eq_C_mul]

theorem full_coeff_limit{α:Type*}{l:Filter α}(F:α→Functional)(G:Functional)(P:Positive G)
    (H:∀p:ℝ[X],Tendsto (fun t↦F t p) l (𝓝 (G p)))(n:ℕ)(i:Fin (n+1)):
    Tendsto (fun t↦fullCoeff (F t) n i) l (𝓝 (fullCoeff G n i)):=by
  by_cases J:i.val<n
  · simpa only [fullCoeff,dif_pos J] using (coefficients_limit F G P H n ⟨i.val,J⟩).neg
  · simpa only [fullCoeff,dif_neg J] using tendsto_const_nhds

theorem pair_read(F:Functional)(p q:ℕ):
    F (primary F p*primary F q)=
      ∑i:Fin (p+1),∑j:Fin (q+1),fullCoeff F p i*fullCoeff F q j*F (X^(i.val+j.val)):=by
  rw [primary_expand F p,primary_expand F q,sum_mul]
  simp_rw [mul_sum]
  simp only [smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,RingHom.id_apply,←pow_add]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

theorem triple_read(F:Functional)(p q r:ℕ):
    F (primary F p*primary F q*primary F r)=
      ∑i:Fin (p+1),∑j:Fin (q+1),∑k:Fin (r+1),
        fullCoeff F p i*fullCoeff F q j*fullCoeff F r k*F (X^(i.val+j.val+k.val)):=by
  rw [primary_expand F p,primary_expand F q,primary_expand F r,sum_mul]
  simp_rw [mul_sum,sum_mul]
  simp only [smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,RingHom.id_apply,←pow_add]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro k _
  ring

theorem pair_limit{α:Type*}{l:Filter α}(F:α→Functional)(G:Functional)(P:Positive G)
    (H:∀z:ℝ[X],Tendsto (fun t↦F t z) l (𝓝 (G z)))(p q:ℕ):
    Tendsto (fun t↦F t (primary (F t) p*primary (F t) q)) l (𝓝 (G (primary G p*primary G q))):=by
  simp_rw [pair_read]
  exact tendsto_finsetSum _ (fun i _↦tendsto_finsetSum _ (fun j _↦
    ((full_coeff_limit F G P H p i).mul (full_coeff_limit F G P H q j)).mul (H _)))

theorem norm_limit{α:Type*}{l:Filter α}(F:α→Functional)(G:Functional)(P:Positive G)
    (H:∀z:ℝ[X],Tendsto (fun t↦F t z) l (𝓝 (G z)))(n:ℕ):
    Tendsto (fun t↦norm (F t) n) l (𝓝 (norm G n)):=by
  simpa only [norm,pow_two] using pair_limit F G P H n n

theorem triple_limit{α:Type*}{l:Filter α}(F:α→Functional)(G:Functional)(P:Positive G)
    (H:∀z:ℝ[X],Tendsto (fun t↦F t z) l (𝓝 (G z)))(p q r:ℕ):
    Tendsto (fun t↦F t (primary (F t) p*primary (F t) q*primary (F t) r)) l
      (𝓝 (G (primary G p*primary G q*primary G r))):=by
  simp_rw [triple_read]
  exact tendsto_finsetSum _ (fun i _↦tendsto_finsetSum _ (fun j _↦tendsto_finsetSum _ (fun k _↦
    (((full_coeff_limit F G P H p i).mul (full_coeff_limit F G P H q j)).mul (full_coeff_limit F G P H r k)).mul (H _))))

theorem three_limit{α:Type*}{l:Filter α}(F:α→Functional)(G:Functional)(P:Positive G)
    (H:∀z:ℝ[X],Tendsto (fun t↦F t z) l (𝓝 (G z)))(p q r:ℕ):
    Tendsto (fun t↦three (F t) p q r) l (𝓝 (three G p q r)):=by
  have A:=norm_limit F G P H p
  have B:=norm_limit F G P H q
  have C:=norm_limit F G P H r
  have D:0<norm G p*norm G q*norm G r:=mul_pos (mul_pos (norm_pos G P p) (norm_pos G P q)) (norm_pos G P r)
  exact (triple_limit F G P H p q r).div (((A.mul B).mul C).sqrt) (sqrt_pos.mpr D).ne'

#print axioms coefficients_limit
#print axioms norm_limit
#print axioms three_limit
end AdS5CFT4.Localization.DefectTopFunctional

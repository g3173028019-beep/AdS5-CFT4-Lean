import AdS5CFT4.Perturbative.SL2ABAHomogeneousBaxter
import AdS5CFT4.Perturbative.SL2ABAPrimaryAction
/-! # Actual arbitrary-spin two-site Bethe creation state is the primary.
The lower-channel descendant cancels precisely because the real
finite-spin physical Hahn Jacobi coefficient is a_n b_n=−β_n,
not because the Bethe state is postulated to be primary. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.ABA
open Complex
open AdS5CFT4.Perturbative.QSC.Hahn
def betheVector(n:ℕ):P:=betheOp n 1
def amplitude:ℕ→ℂ
  | 0=>1
  | n+1=>amplitude n*a n

theorem betheOp_one:betheOp 1=K:=by
  unfold betheOp
  have P0:jacPolyC 1=Polynomial.X:=by simp [jacPolyC,realHahn]
  rw [P0,Polynomial.homogenize_X (by decide:1≠0)]
  simp [opEval_X0]

theorem actual_primary_pair(n:ℕ):
    betheVector n=amplitude n • primary n ∧
    betheVector (n+1)=amplitude (n+1) • primary (n+1):=by
  induction n with
  | zero=>
    constructor
    · simp [betheVector,betheOp_zero,amplitude,primary]
    · rw [betheVector,betheOp_one]
      have Z:primary 0=1:=by simp [primary]
      rw [←Z,K_primary_zero]
      simp [amplitude,MvPolynomial.smul_eq_C_mul]
  | succ n ih=>
    refine ⟨ih.2,?_⟩
    change betheVector (n+2)=amplitude (n+2) • primary (n+2)
    unfold betheVector
    rw [betheOp_recurrence]
    change K (betheVector (n+1))+(jacBeta n:ℂ) • R (R (betheVector n))=_
    rw [ih.1,ih.2,map_smul,map_smul,map_smul,K_primary_recurrence]
    simp only [←MvPolynomial.smul_eq_C_mul,smul_add,smul_smul]
    have Z:amplitude (n+1)*b n+(jacBeta n:ℂ)*amplitude n=0:=by
      rw [amplitude]
      linear_combination amplitude n*a_b_beta n
    have E:(amplitude (n+1)*a (n+1)) • primary (n+2)+
      (amplitude (n+1)*b n) • R (R (primary n))+
      ((jacBeta n:ℂ)*amplitude n) • R (R (primary n))=
      (amplitude (n+1)*a (n+1)) • primary (n+2):=by
      rw [add_assoc,←add_smul,Z,zero_smul,add_zero]
    exact E

theorem actual_bethe_primary(n:ℕ):
    ((List.ofFn fun i:Fin n=>COp (rootC n i)).prod) 1=amplitude n • primary n:=by
  rw [←betheOp_actual_root_product]
  exact (actual_primary_pair n).1

theorem amplitude_nonzero(n:ℕ):amplitude n≠0:=by
  induction n with
  | zero=>norm_num [amplitude]
  | succ n H=>
    rw [amplitude]
    apply mul_ne_zero H
    unfold a
    have A:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
    have B:2*(n:ℂ)+1≠0:=by exact_mod_cast (show 2*n+1≠0 by omega)
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ A)) (mul_ne_zero (by norm_num) B)

theorem amplitude_closed(n:ℕ):amplitude n=
    (-1:ℂ)^n*(n.factorial:ℂ)^4/((2*n).factorial:ℂ):=by
  induction n with
  | zero=>norm_num [amplitude]
  | succ n H=>
    rw [amplitude,H,a,pow_succ (-1:ℂ),Nat.factorial_succ,
      show 2*(n+1)=2*n+2 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    have N:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    have D:((2*n).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (2*n)
    have A:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
    have B:2*(n:ℂ)+1≠0:=by exact_mod_cast (show 2*n+1≠0 by omega)
    have B0:1+(n:ℂ)*2≠0:=by simpa [add_comm,mul_comm] using B
    have Q:2+(n:ℂ)*6+(n:ℂ)^2*4≠0:=by
      rw [show 2+(n:ℂ)*6+(n:ℂ)^2*4=2*((n:ℂ)+1)*(1+(n:ℂ)*2) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) A) B0
    field_simp [N,D,A,B] <;> ring_nf
    field_simp [B0,Q] <;> ring
end AdS5CFT4.Perturbative.SL2.ABA
#print axioms AdS5CFT4.Perturbative.SL2.ABA.actual_bethe_primary
#print axioms AdS5CFT4.Perturbative.SL2.ABA.amplitude_closed

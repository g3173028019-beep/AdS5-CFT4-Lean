import AdS5CFT4.Perturbative.SL2GeneralBetheExistence
/-! # Real physical one-loop SL(2) Bethe roots, actual complex equation.
The noncompact reciprocal scattering and self sign are kept exactly.
The allowed consecutive-number offsets k+1−L/2, k∈Fin(L−1),
give a strictly interior margin 1 in the proved coercive action.
Every nondecreasing offset array therefore determines exactly one
strictly ordered real root array on its specified logarithmic branch. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open Complex Real Finset
open AdS5CFT4.Perturbative.QSC.Hahn AdS5CFT4.Perturbative.XXX.Counting

def rationalBethe {n:ℕ}(L:ℕ)(r:Fin n→ℝ)(i:Fin n):Prop:=
  factor (1/2) (r i)^L= -(∏j:Fin n,(factor 1 (r i-r j))⁻¹)

theorem actual_general_quantization {n:ℕ}(L:ℕ)(r:Fin n→ℝ)(i:Fin n):
    rationalBethe L r i↔
      Complex.exp (-(2*phase L r (r i):ℝ)*I)*(-1:ℂ)^L=(-1:ℂ)^(n+1):=by
  unfold rationalBethe
  simp_rw [factor_phase (by norm_num:(0:ℝ)<1/2),reciprocal_phase (by norm_num:(0:ℝ)<1)]
  rw [neg_eq_neg_one_mul,mul_pow,←Complex.exp_nat_mul]
  have P:(∏j:Fin n,-Complex.exp ((theta 1 (r i-r j):ℂ)*I))=
      (-1:ℂ)^n*Complex.exp (∑j:Fin n,(theta 1 (r i-r j):ℂ)*I):=by
    have Q:(∏j:Fin n,-Complex.exp ((theta 1 (r i-r j):ℂ)*I))=
        ∏j:Fin n,(-1:ℂ)*Complex.exp ((theta 1 (r i-r j):ℂ)*I):=by
      refine prod_congr rfl fun j _=>?_
      rw [neg_one_mul]
    rw [Q,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Complex.exp_sum]
  rw [P]
  let z:ℂ:=∑j:Fin n,(theta 1 (r i-r j):ℂ)*I
  have E:-(2*phase L r (r i):ℝ)*I=(L:ℂ)*(-(theta (1/2) (r i):ℂ)*I)-z:=by
    unfold phase theta z
    rw [show r i/(1/2:ℝ)=2*r i by ring]
    push_cast
    rw [←sum_mul]
    simp only [theta,div_one,Complex.ofReal_mul,Complex.ofReal_ofNat,←mul_sum]
    ring
  rw [E,Complex.exp_sub]
  have N:Complex.exp z≠0:=Complex.exp_ne_zero _
  rw [div_mul_eq_mul_div,div_eq_iff N,pow_succ]
  constructor <;> intro H <;> linear_combination H

def gridOffset {n L:ℕ}(k:Fin n→Fin (L-1))(i:Fin n):ℝ:=(k i).val+1-(L:ℝ)/2

theorem grid_margin {n L:ℕ}(HL:2≤L)(k:Fin n→Fin (L-1))(i:Fin n):
    |gridOffset k i|≤(L:ℝ)/2-1:=by
  have K:((k i).val:ℝ)+1≤(L:ℝ)-1:=by
    have E:(k i).val < L-1:=(k i).isLt
    have F:((k i).val:ℝ)+1≤((L-1:ℕ):ℝ):=by exact_mod_cast (show (k i).val+1≤L-1 by omega)
    rwa [Nat.cast_sub (by omega:1≤L),Nat.cast_one] at F
  have P:0≤((k i).val:ℝ):=by positivity
  unfold gridOffset
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem grid_offset_monotone {n L:ℕ}(k:Fin n→Fin (L-1))(K:Monotone k):
    Monotone (gridOffset k):=by
  intro i j H
  have E:((k i).val:ℝ)≤(k j).val:=by exact_mod_cast K H
  unfold gridOffset
  linarith

theorem grid_phase_exp {n L:ℕ}(k:Fin n→Fin (L-1))(i:Fin n):
    Complex.exp (-(2*target (gridOffset k) i:ℝ)*I)*(-1:ℂ)^L=(-1:ℂ)^(n+1):=by
  have E:-(2*target (gridOffset k) i:ℝ)*I=
      ((L+n+1:ℕ):ℂ)*(π*I)+((i.val+(k i).val+2:ℕ):ℂ)*(-(2*π*I)):=by
    unfold target gridOffset
    rw [base_formula]
    push_cast
    ring
  rw [E,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,
    Complex.exp_nat_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,one_pow,mul_one]
  rw [show L+n+1=L+(n+1) by omega,pow_add]
  calc
    _=(-1:ℂ)^(n+1)*((-1:ℂ)^L)^2:=by ring
    _=_:=by rw [←pow_mul,mul_comm L 2,pow_mul];norm_num

theorem physical_grid_roots {n L:ℕ}(HL:2≤L)(k:Fin n→Fin (L-1))(K:Monotone k):
    ∃!r:Fin n→ℝ,StrictMono r ∧
      (∀i,phase L r (r i)=target (gridOffset k) i) ∧ (∀i,rationalBethe L r i):=by
  obtain ⟨r,H,U⟩:=unique_actual_log_roots HL (gridOffset k) (δ:=1) (by norm_num) (grid_margin HL k)
  refine ⟨r,⟨actual_roots_ordered HL _ r (grid_offset_monotone k K) H,H,?_⟩,?_⟩
  · intro i
    rw [actual_general_quantization,H i]
    exact grid_phase_exp k i
  · intro s S
    exact U s S.2.1

end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.actual_general_quantization
#print axioms AdS5CFT4.Perturbative.SL2.General.physical_grid_roots

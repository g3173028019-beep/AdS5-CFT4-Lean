import AdS5CFT4.Perturbative.SL2GeneralYangYangCoercive
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-! # Unique real physical logarithmic roots at arbitrary length and spin.
A genuine global minimizer of the actual coercive action is stationary
in every coordinate direction. The strict positive line Hessian
ensures uniqueness; a sorted distinct target array implies strictly
ordered roots, without assuming a separate-spacing condition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset Filter

theorem phase_strict {n L:ℕ}(HL:2≤L)(r:Fin n→ℝ):StrictMono (phase L r):=by
  intro x y H
  have A:arctan (2*x)< arctan (2*y):=arctan_strictMono (by linarith)
  have B:(∑j,arctan (x-r j))≤∑j,arctan (y-r j):=
    sum_le_sum fun j _=>arctan_strictMono.monotone (sub_le_sub_right H.le _)
  have D:0 < (L:ℝ):=by exact_mod_cast (show 0 < L by omega)
  unfold phase
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left A D) B

theorem minimizer_stationary {n L:ℕ}(b r:Fin n→ℝ)
    (H:∀s,action L b r≤action L b s):∀i,phase L r (r i)=b i:=by
  intro i
  let v:Fin n→ℝ:=fun j=>if j=i then 1 else 0
  have R0:rootPath r v 0=r:=by funext j;simp [rootPath]
  have M:IsLocalMin (fun t=>action L b (rootPath r v t)) 0:=by
    apply Filter.Eventually.of_forall
    intro t
    change action L b (rootPath r v 0)≤action L b (rootPath r v t)
    rw [R0]
    exact H _
  have Z:=M.hasDerivAt_eq_zero (action_line_jet L b r v 0)
  rw [line_gradient,R0] at Z
  simp only [v,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at Z
  exact sub_eq_zero.mp Z

theorem unique_actual_log_roots {n L:ℕ}(HL:2≤L)(a:Fin n→ℝ){δ:ℝ}(D:0 < δ)
    (A:∀i,|a i|≤(L:ℝ)/2-δ):
    ∃!r:Fin n→ℝ,∀i,phase L r (r i)=target a i:=by
  obtain ⟨r,H⟩:=actual_minimizer HL a D A
  have R:=minimizer_stationary (target a) r H
  exact ⟨r,R,fun s S=>actual_stationary_unique HL (target a) s r S R⟩

theorem ordered_targets {n:ℕ}(a:Fin n→ℝ)(A:Monotone a):StrictMono (target a):=by
  intro i j H
  unfold target
  rw [base_formula,base_formula]
  have I:(i.val:ℝ)< j.val:=by exact_mod_cast H
  have D:=mul_lt_mul_of_pos_left I Real.pi_pos
  have E:=mul_le_mul_of_nonneg_left (A H.le) Real.pi_pos.le
  linarith

theorem actual_roots_ordered {n L:ℕ}(HL:2≤L)(a r:Fin n→ℝ)(A:Monotone a)
    (H:∀i,phase L r (r i)=target a i):StrictMono r:=by
  intro i j J
  apply (phase_strict HL r).lt_iff_lt.mp
  rw [H i,H j]
  exact ordered_targets a A J

theorem actual_phase_bounds {n L:ℕ}(HL:2≤L)(r:Fin (n+1)→ℝ)(i:Fin (n+1)):
    -(π/2)*((L:ℝ)+n)< phase L r (r i) ∧
    phase L r (r i)<(π/2)*((L:ℝ)+n):=by
  have E:(∑j:Fin (n+1),arctan (r i-r j))=∑j∈univ.erase i,arctan (r i-r j):=by
    rw [←sum_erase_add _ _ (mem_univ i),sub_self,arctan_zero,add_zero]
  have U:∑j∈univ.erase i,arctan (r i-r j)≤(n:ℝ)*(π/2):=by
    have H:=sum_le_sum (s:=univ.erase i) (fun j _=>(arctan_lt_pi_div_two (r i-r j)).le)
    simpa [sum_const,card_erase_of_mem (mem_univ i),nsmul_eq_mul] using H
  have D:-(n:ℝ)*(π/2)≤∑j∈univ.erase i,arctan (r i-r j):=by
    have H:=sum_le_sum (s:=univ.erase i) (fun j _=>(neg_pi_div_two_lt_arctan (r i-r j)).le)
    simpa [sum_const,card_erase_of_mem (mem_univ i),nsmul_eq_mul,neg_mul,mul_neg] using H
  have L0:0 < (L:ℝ):=by exact_mod_cast (show 0 < L by omega)
  have P:=mul_lt_mul_of_pos_left (arctan_lt_pi_div_two (2*r i)) L0
  have Q:=mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan (2*r i)) L0
  unfold phase
  rw [E]
  constructor <;> linarith

theorem necessary_offset_margin {n L:ℕ}(HL:2≤L)(a r:Fin (n+1)→ℝ)(A:Monotone a)
    (H:∀i,phase L r (r i)=target a i):∀i,|a i|<(L:ℝ)/2:=by
  have Z:-(π/2)*((L:ℝ)+n)< target a 0:=by rw [←H 0];exact (actual_phase_bounds HL r 0).1
  have U:target a (Fin.last n)<(π/2)*((L:ℝ)+n):=by rw [←H (Fin.last n)];exact (actual_phase_bounds HL r _).2
  unfold target at Z U
  rw [base_formula] at Z U
  simp only [Fin.val_zero,Fin.val_last,Nat.cast_succ,Nat.cast_zero,zero_sub,add_sub_cancel_right] at Z U
  have L0:-((L:ℝ)/2)< a 0:=by
    by_contra! K
    have K0:=mul_le_mul_of_nonneg_left K pi_pos.le
    linarith
  have L1:a (Fin.last n)<(L:ℝ)/2:=by
    by_contra! K
    have K0:=mul_le_mul_of_nonneg_left K pi_pos.le
    linarith
  intro i
  apply abs_lt.mpr
  exact ⟨L0.trans_le (A (Fin.zero_le i)),(A (Fin.le_last i)).trans_lt L1⟩
end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.unique_actual_log_roots
#print axioms AdS5CFT4.Perturbative.SL2.General.necessary_offset_margin

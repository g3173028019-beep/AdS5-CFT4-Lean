import AdS5CFT4.Localization.BoundaryMatterDualIntegral
import AdS5CFT4.Localization.BoundaryMatterWard
/-! Both protected BOE sectors are strictly positive for arbitrary
integer n≥1 and finite positive coupling: exact Fourier-dual
integrals reflect the physical coupling derivative. The physical
Ward dictionary is inherited; positivity does not assume it.
The n=1 self-dual partition identity uses actual Fourier equality. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter
open AdS4CFT3.QuantumGas AdS4CFT3.Oscillatory

def dualS(s:ℝ):ℝ:=log (16*π^2)-s

theorem β_dual(s:ℝ):β (dualS s)=π^2/β s:=by
  unfold β dualS
  rw [neg_sub,exp_sub,exp_log (by positivity),exp_neg]
  field_simp [pi_ne_zero,(exp_pos s).ne'];ring
theorem free_dual{n:ℕ}(N:0<n)(s:ℝ):
    F (dualWeight n N) (dualS s)=F (hyperWeight n) s:=by
  unfold F
  rw [β_dual,dual_partition N (div_pos (by positivity) (β_pos s))]
  have E:π^2/(π^2/β s)=β s:=by field_simp [pi_ne_zero,(β_pos s).ne']
  rw [E,log_mul (sqrt_pos.mpr (by positivity [β_pos s])).ne' (part_pos (hyperWeight n) (β_pos s)).ne',
    log_sqrt (by positivity [β_pos s]),log_div pi_ne_zero (div_ne_zero (by positivity [β_pos s]) (β_pos s).ne'),
    log_div (by positivity) (β_pos s).ne',log_pow]
  ring

theorem F1_reflect{n:ℕ}(N:0<n)(s:ℝ):
    deriv (F (hyperWeight n)) s= -deriv (F (dualWeight n N)) (dualS s):=by
  rw [show F (hyperWeight n)=fun s↦F (dualWeight n N) (dualS s) from funext (fun s↦(free_dual N s).symm)]
  unfold dualS
  rw [deriv_comp_const_sub]
theorem F2_reflect{n:ℕ}(N:0<n)(s:ℝ):
    iteratedDeriv 2 (F (hyperWeight n)) s=iteratedDeriv 2 (F (dualWeight n N)) (dualS s):=by
  rw [show F (hyperWeight n)=fun s↦F (dualWeight n N) (dualS s) from funext (fun s↦(free_dual N s).symm)]
  unfold dualS
  rw [iteratedDeriv_comp_const_sub]
  norm_num

theorem rhoMinus_exact_dual{n:ℕ}(N:0<n)(s:ℝ):
    rhoMinus (hyperWeight n) s=8*(β (dualS s))^2*variance (dualWeight n N) (β (dualS s)):=by
  rw [←rhoPlus_exact]
  unfold rhoMinus rhoPlus
  rw [F1_reflect N,F2_reflect N];ring
theorem rhoMinus_strict{n:ℕ}(N:0<n)(s:ℝ):0<rhoMinus (hyperWeight n) s:=by
  rw [rhoMinus_exact_dual N]
  positivity [β_pos (dualS s),variance_strict (dualWeight n N) (β_pos (dualS s))]

theorem strict_both{n:ℕ}(N:0<n)(s:ℝ):
    iteratedDeriv 2 (F (hyperWeight n)) s+|deriv (F (hyperWeight n)) s|<1/4:=by
  have A:=rhoPlus_strict (hyperWeight n) s
  have B:=rhoMinus_strict N s
  unfold rhoPlus at A
  unfold rhoMinus at B
  rw [abs_eq_max_neg]
  rcases le_or_gt (deriv (F (hyperWeight n)) s) (-deriv (F (hyperWeight n)) s) with P|P
  · rw [max_eq_right P];linarith
  · rw [max_eq_left P.le];linarith

theorem one_weight_selfdual(p:ℝ):gammaWeight 1 p=(hyperWeight 1).w p:=by
  have H:=raw_transform (n:=1) (by decide) p
  simp only [pow_one] at H
  rw [sech_transform,Complex.ofReal_inj] at H
  unfold gammaWeight
  have E:Real.Gamma (1:ℝ)=1:=Real.Gamma_one
  rw [Nat.cast_one,E,div_one] at H
  change ‖Complex.Gamma (freq 1 p)‖^2/(2*π*Real.Gamma 1)=(2*cosh (π*p))⁻¹^1
  rw [E,mul_one,pow_one,←H]
  have P:0<cosh (π*p):=cosh_pos _
  field_simp [pi_ne_zero,P.ne'] <;> ring

theorem selfdual_free(s:ℝ):F (hyperWeight 1) (dualS s)=F (hyperWeight 1) s:=by
  have E:(dualWeight 1 (by decide)).w=(hyperWeight 1).w:=funext one_weight_selfdual
  have J:part (dualWeight 1 (by decide)) (β (dualS s))=part (hyperWeight 1) (β (dualS s)):=by unfold part density;rw [E]
  have H:=free_dual (n:=1) (by decide) s
  unfold F at H ⊢
  rw [J] at H;exact H
theorem selfdual_stationary:
    deriv (F (hyperWeight 1)) (log (4*π))=0:=by
  have H:dualS (log (4*π))=log (4*π):=by
    unfold dualS
    have E:16*π^2=(4*π)^2:=by ring
    rw [E,log_pow]
    ring
  have G:F (hyperWeight 1)=fun s↦F (hyperWeight 1) (dualS s):=funext (fun s↦(selfdual_free s).symm)
  have J:deriv (F (hyperWeight 1)) (log (4*π))= -deriv (F (hyperWeight 1)) (dualS (log (4*π))):=by
    conv_lhs=>rw [G]
    unfold dualS
    rw [deriv_comp_const_sub]
  rw [H] at J
  linarith

#print axioms strict_both
#print axioms rhoMinus_exact_dual
#print axioms selfdual_stationary
end AdS5CFT4.Localization.BoundaryMatter

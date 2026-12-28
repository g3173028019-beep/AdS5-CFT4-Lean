import AdS5CFT4.Perturbative.SU2FoldedCharges

/-! Fast-spin limit of the measured classical folded
string: J(κ−J) tends to the independently measured
spatial LL functional. No formal series truncation.
The filling fraction is read from the actual two charges.
With the physical common factor √λ, this is the
coefficient Jphysical(Ephysical−Jphysical)/λ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Folded
open Real Filter
open scoped Topology
variable {q:ℝ}
def J(Q:0 < q)(H:q < 1)(ω:ℝ):ℝ:=J1 Q H ω+J2 Q H ω

theorem J_formula(Q:0 < q)(H:q < 1)(ω:ℝ):
    J Q H ω=ω*fillC q+omega2 q ω*fillR q:=by
  rw [J,(true_charges Q H ω).1,(true_charges Q H ω).2]

theorem normalized_sqrt {ω A:ℝ}(W:0 < ω)(N:0≤A):
    sqrt (ω^2+A)/ω=sqrt (1+A*(ω⁻¹)^2):=by
  have B:0≤1+A*(ω⁻¹)^2:=by positivity
  have I:ω^2+A=ω^2*(1+A*(ω⁻¹)^2):=by field_simp [W.ne'] <;>ring
  rw [I,Real.sqrt_mul (sq_nonneg ω),sqrt_sq W.le]
  field_simp [W.ne']

theorem rationalized_sqrt {ω A:ℝ}(W:0 < ω)(N:0≤A):
    ω*(sqrt (ω^2+A)-ω)=A/(sqrt (1+A*(ω⁻¹)^2)+1):=by
  have R:=normalized_sqrt W N
  have I:sqrt (1+A*(ω⁻¹)^2)=sqrt (ω^2+A)/ω:=R.symm
  rw [I]
  have P:0 < sqrt (ω^2+A)/ω+1:=by positivity
  apply (eq_div_iff P.ne').2
  field_simp [W.ne']
  linear_combination (Real.sq_sqrt (show 0≤ω^2+A by positivity))

theorem gap_limit (A:ℝ)(N:0≤A):
    Tendsto (fun ω:ℝ=>ω*(sqrt (ω^2+A)-ω)) atTop (𝓝 (A/2)):=by
  let F:=fun z:ℝ=>A/(sqrt (1+A*z^2)+1)
  have C:ContinuousAt F 0:=by unfold F;fun_prop (disch:=norm_num)
  have L:=C.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have e:∀ᶠ ω:ℝ in atTop, F (ω⁻¹)=ω*(sqrt (ω^2+A)-ω):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ω W
    exact (rationalized_sqrt W N).symm
  simpa [F,Function.comp_def,show (1:ℝ)+1=2 by norm_num] using L.congr' e

theorem ratio_limit (A:ℝ)(N:0≤A):
    Tendsto (fun ω:ℝ=>sqrt (ω^2+A)/ω) atTop (𝓝 1):=by
  let F:=fun z:ℝ=>sqrt (1+A*z^2)
  have C:Continuous F:=by unfold F;fun_prop
  have L:=(C.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have e:∀ᶠ ω:ℝ in atTop, F (ω⁻¹)=sqrt (ω^2+A)/ω:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ω W
    exact (normalized_sqrt W N).symm
  simpa [F] using L.congr' e

theorem spin_ratio_limit(Q:0 < q)(H:q < 1):
    Tendsto (fun ω:ℝ=>J Q H ω/ω) atTop (𝓝 1):=by
  have A:=ratio_limit (w q^2) (sq_nonneg _)
  have B:=((A.mul_const (fillR q)).const_add (fillC q))
  have e:∀ᶠ ω:ℝ in atTop, fillC q+sqrt (ω^2+w q^2)/ω*fillR q=J Q H ω/ω:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ω W
    rw [J_formula,omega2]
    field_simp [W.ne']
  have R:=B.congr' e
  simpa [show fillC q+fillR q=1 by unfold fillR;ring] using R

theorem actual_gap_limit(Q:0 < q)(H:q < 1):
    Tendsto (fun ω:ℝ=>ω*(kappa q ω-J Q H ω)) atTop (𝓝 (LL Q H)):=by
  have A:=gap_limit (w q^2*q^2) (by positivity)
  have B:=gap_limit (w q^2) (sq_nonneg _)
  have L:=A.sub (B.mul_const (fillR q))
  have e(ω:ℝ):ω*(sqrt (ω^2+w q^2*q^2)-ω)-
      ω*(sqrt (ω^2+w q^2)-ω)*fillR q=ω*(kappa q ω-J Q H ω):=by
    rw [J_formula,kappa,omega2]
    unfold fillR
    ring
  have R:=L.congr' (Eventually.of_forall e)
  rwa [measured_LL Q H,show w q^2/2*(q^2-fillR q)=w q^2*q^2/2-w q^2/2*fillR q by ring]

theorem physical_fast_limit(Q:0 < q)(H:q < 1):
    Tendsto (fun ω:ℝ=>J Q H ω*(kappa q ω-J Q H ω)) atTop (𝓝 (LL Q H)):=by
  have L:=(spin_ratio_limit Q H).mul (actual_gap_limit Q H)
  have e:∀ᶠ ω:ℝ in atTop, J Q H ω/ω*(ω*(kappa q ω-J Q H ω))=
      J Q H ω*(kappa q ω-J Q H ω):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ω W
    field_simp [W.ne']
  simpa using L.congr' e

theorem actual_filling_limit(Q:0 < q)(H:q < 1):
    Tendsto (fun ω:ℝ=>J2 Q H ω/J Q H ω) atTop (𝓝 (fillR q)):=by
  have A:=(ratio_limit (w q^2) (sq_nonneg _)).mul_const (fillR q)
  have L:=A.div (spin_ratio_limit Q H) one_ne_zero
  have e:∀ᶠ ω:ℝ in atTop, (sqrt (ω^2+w q^2)/ω*fillR q)/(J Q H ω/ω)=
      J2 Q H ω/J Q H ω:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ω W
    rw [(true_charges Q H ω).2,omega2]
    by_cases Z:J Q H ω=0
    · simp [Z]
    · field_simp [W.ne',Z]
  simpa using L.congr' e

#print axioms physical_fast_limit
#print axioms actual_filling_limit
end AdS5CFT4.Perturbative.SU2Folded

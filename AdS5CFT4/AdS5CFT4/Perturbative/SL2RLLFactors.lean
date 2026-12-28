import AdS5CFT4.Perturbative.SL2RLLPrimary
/-! Selected actual off-diagonal primary RLL equation:
the product lowers total spin s+1 to s, so it necessarily
sees two different R eigenchannels. With r_0=1 it determines
the finite rational product, whose strong algebraic inversion
and exact derivative are independently checked. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Real

def rFactor:ℕ→ℝ→ℝ
  | 0=>fun _=>1
  | s+1=>fun z=>rFactor s z*((s+1:ℝ)+z)/((s+1:ℝ)-z)

/-- The scalar residual of the literal lowering Lax component
on the degree-(s+1) primary, not a same-channel scalar relation. -/
def primaryResidual(ρ:ℕ→ℝ)(u v:ℝ)(s:ℕ)(x y:ℝ):ℝ:=
  ρ s*laxProduct u v 0 1 (primary (s+1)) x y-
    ρ (s+1)*laxProduct v u 0 1 (primary (s+1)) x y

theorem actual_channel_recurrence(ρ:ℕ→ℝ)(u v:ℝ)(s:ℕ):
    (∀x y,primaryResidual ρ u v s x y=0) ↔
      ρ s*((s+1:ℝ)+(u-v))=ρ (s+1)*((s+1:ℝ)-(u-v)):=by
  constructor
  · intro H
    have E:=H 1 0
    unfold primaryResidual at E
    rw [primary_lower_lax,primary_lower_lax] at E
    simp [primary] at E
    have S:((s:ℝ)+1)≠0:=by positivity
    apply (mul_right_inj' S).mp
    linear_combination E
  · intro H x y
    unfold primaryResidual
    rw [primary_lower_lax,primary_lower_lax]
    push_cast
    linear_combination (s+1:ℝ)*primary s x y*H

theorem r_factor_rll(u v:ℝ)(U:|u-v|<1)(s:ℕ)(x y:ℝ):
    primaryResidual (fun n=>rFactor n (u-v)) u v s x y=0:=by
  apply (actual_channel_recurrence _ _ _ _).mpr _ x y
  have B:((s+1:ℝ)-(u-v))≠0:=by
    have P: u-v<1:=(le_abs_self _).trans_lt U
    linarith
  simp only [rFactor]
  field_simp [B]

theorem r_factor_unique(ρ:ℕ→ℝ)(u v:ℝ)(U:|u-v|<1)(N:ρ 0=1)
    (E:∀s x y,primaryResidual ρ u v s x y=0):∀s,ρ s=rFactor s (u-v):=by
  intro s
  induction s with
  | zero=>exact N
  | succ s H=>
    have T:=(actual_channel_recurrence ρ u v s).mp (E s)
    have B:((s+1:ℝ)-(u-v))≠0:=by
      have P: u-v<1:=(le_abs_self _).trans_lt U
      linarith
    simp only [rFactor,←H]
    exact (eq_div_iff B).2 T.symm

theorem r_factor_zero(s:ℕ):rFactor s 0=1:=by
  induction s with
  | zero=>rfl
  | succ s H=>simp [rFactor,H] <;> positivity

theorem ratio_jet(s:ℕ):
    HasDerivAt (fun z:ℝ=>((s+1:ℝ)+z)/((s+1:ℝ)-z)) (2/(s+1:ℝ)) 0:=by
  have A:((s:ℝ)+1)≠0:=by positivity
  have H:=((hasDerivAt_id' (0:ℝ)).const_add (s+1:ℝ)).div
    ((hasDerivAt_id' (0:ℝ)).const_sub (s+1:ℝ)) (by simpa using A)
  convert H using 1
  simp only [zero_sub,add_zero,id_eq,neg_mul,one_mul,sub_neg_eq_add]
  field_simp [A] <;> ring

theorem r_factor_jet(s:ℕ):
    HasDerivAt (rFactor s) (2*(harmonic s:ℝ)) 0:=by
  induction s with
  | zero=>simpa [rFactor] using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | succ s H=>
    have T:=H.mul (ratio_jet s)
    convert T using 1
    · funext z;rw [rFactor];simp only [Pi.mul_apply];ring
    · rw [harmonic_step_real,r_factor_zero]
      have A:((s:ℝ)+1)≠0:=by positivity
      simp only [add_zero,sub_zero,one_mul]
      rw [div_self A];ring

theorem r_factor_inversion(s:ℕ)(z:ℝ)(U:|z|<1):rFactor s z*rFactor s (-z)=1:=by
  induction s with
  | zero=>simp [rFactor]
  | succ s H=>
    have A:0<(s+1:ℝ)+z:=by
      have Z: -1<z:=(abs_lt.mp U).1
      linarith
    have B:0<(s+1:ℝ)-z:=by
      have Z:z<1:=(abs_lt.mp U).2
      linarith
    simp only [rFactor,sub_neg_eq_add,←sub_eq_add_neg]
    calc
      _=(rFactor s z*rFactor s (-z))*(((s+1:ℝ)+z)/((s+1:ℝ)-z)*(((s+1:ℝ)-z)/((s+1:ℝ)+z))):=by ring
      _=1:=by rw [H];field_simp [A.ne',B.ne'] <;> ring

#print axioms actual_channel_recurrence
#print axioms r_factor_unique
#print axioms r_factor_jet
#print axioms r_factor_inversion
end AdS5CFT4.Perturbative.SL2

import AdS5CFT4.Perturbative.QSCHahnMomentBetaBounds

/-! Uniform support control of the *actual* finite-spin
QSC roots via the exact Jacobi recurrence. Normalize
each monic polynomial value by the same positive
R^j, where R=S/4+1. The maximal absolute component
gives |u|≤2R without assuming a matrix spectral theorem,
a density, or root spacing at high spin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Complex Polynomial Finset
open scoped BigOperators

def supportR(S:ℕ):ℝ:=(S:ℝ)/4+1
def scaledValue(R u:ℝ)(j:ℕ):ℝ:=(realHahn j).eval u/R^j

theorem actual_real_zero(S:ℕ)(i:Fin S):(realHahn S).eval (rootOrder S i)=0:=by
  have H:=ordered_root S i
  rw [q_jacobi] at H
  have E:jacValue S (rootOrder S i:ℂ)=0:=(mul_eq_zero.mp H).resolve_left (jacScale_ne S)
  unfold jacValue at E
  rw [Polynomial.aeval_def] at E
  have Q:Polynomial.eval₂ Complex.ofRealHom ((rootOrder S i:ℝ):ℂ) (realHahn S)=
      Complex.ofReal ((realHahn S).eval (rootOrder S i:ℝ)):=by
    exact Polynomial.eval₂_hom (p:=realHahn S) Complex.ofRealHom (rootOrder S i:ℝ)
  change Polynomial.eval₂ Complex.ofRealHom (rootOrder S i:ℂ) (realHahn S)=0 at E
  rw [Q] at E
  exact_mod_cast E

theorem beta_support(S j:ℕ)(H:j+1<S):jacBeta j≤supportR S^2:=by
  have B:((j:ℝ)+1)≤(S:ℝ):=by exact_mod_cast H.le
  have Q:0≤(j:ℝ):=Nat.cast_nonneg j
  have V:0≤(S:ℝ):=Nat.cast_nonneg S
  have L:= (beta_error_bound j).2
  unfold leadingBeta at L
  unfold supportR
  nlinarith [mul_nonneg (sub_nonneg.mpr B) (show 0≤(S:ℝ)+(j:ℝ)+1 by positivity)]

theorem scaled_value0(R u:ℝ):scaledValue R u 0=1:=by simp [scaledValue,realHahn]
theorem scaled_left(R u:ℝ)(R0:0 < R):u=R*scaledValue R u 1:=by
  simp [scaledValue,realHahn]
  field_simp [R0.ne']

theorem scaled_recurrence(R u:ℝ)(R0:0 < R)(j:ℕ):
    u*scaledValue R u (j+1)=
      R*scaledValue R u (j+2)+jacBeta j/R*scaledValue R u j:=by
  unfold scaledValue
  rw [show realHahn (j+2)=X*realHahn (j+1)-C (jacBeta j)*realHahn j by rfl]
  simp only [eval_sub,eval_mul,eval_C,eval_X,pow_succ]
  field_simp [R0.ne',pow_ne_zero j R0.ne']
  <;>ring

theorem actual_root_support(S:ℕ)(i:Fin S):
    |(rootOrder S i:ℝ)|≤2*supportR S:=by
  let R:=supportR S
  let u:ℝ:=rootOrder S i
  let v:=scaledValue R u
  have RS:0 < R:=by unfold R supportR;positivity
  have S0:0<S:=Nat.zero_lt_of_lt i.isLt
  have V0:v 0=1:=scaled_value0 R u
  have VS:v S=0:=by unfold v scaledValue u;rw [actual_real_zero];simp
  obtain ⟨k,K,H⟩:=exists_max_image (range S) (fun j=>|v j|) ⟨0,mem_range.mpr S0⟩
  have Klt:k<S:=mem_range.mp K
  have A0:1≤|v k|:=by simpa [V0] using H 0 (mem_range.mpr S0)
  have M:0 < |v k|:=by linarith
  have U:∀j≤S,|v j|≤|v k|:=by
    intro j J
    rcases eq_or_lt_of_le J with rfl|J
    · rw [VS,abs_zero];exact abs_nonneg _
    · exact H j (mem_range.mpr J)
  have Bound:|u| * |v k| ≤ (2*R) * |v k|:=by
    cases k with
    | zero=>
      have E:=scaled_left R u RS
      change u=R*v 1 at E
      simp only [V0,abs_one,mul_one]
      rw [E,abs_mul,abs_of_pos RS]
      have P:=U 1 (by omega)
      rw [V0,abs_one] at P
      nlinarith [mul_le_mul_of_nonneg_left P RS.le]
    | succ j=>
      have E:=scaled_recurrence R u RS j
      change u*v (j+1)=R*v (j+2)+jacBeta j/R*v j at E
      have B:jacBeta j/R≤R:=(div_le_iff₀ RS).2 (by simpa [pow_two,R] using beta_support S j Klt)
      have C:0≤jacBeta j/R:=div_nonneg (jacBeta_pos j).le RS.le
      rw [←abs_mul,E]
      calc
        _ ≤ |R*v (j+2)| + |jacBeta j/R*v j|:=abs_add_le _ _
        _ ≤ R * |v (j+1)| + R * |v (j+1)|:=by
          rw [abs_mul,abs_mul,abs_of_pos RS,abs_of_nonneg C]
          exact add_le_add (mul_le_mul_of_nonneg_left (U _ (by omega)) RS.le)
            (mul_le_mul B (U _ (by omega)) (abs_nonneg _) RS.le)
        _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_right M).mp Bound

theorem actual_scaled_support(S:ℕ)(i:Fin S):
    |(rootOrder S i:ℝ)/(S:ℝ)|≤1/2+2/(S:ℝ):=by
  have P:0<(S:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [abs_div,abs_of_pos P,(div_le_iff₀ P)]
  have H:=actual_root_support S i
  unfold supportR at H
  calc
    _ ≤ 2*((S:ℝ)/4+1) := H
    _ = _ := by field_simp [P.ne'] <;>ring

#print axioms actual_root_support
#print axioms actual_scaled_support
end AdS5CFT4.Perturbative.QSC.Hahn

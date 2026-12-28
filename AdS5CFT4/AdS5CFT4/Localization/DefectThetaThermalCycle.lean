import AdS5CFT4.Localization.DefectThetaRootRows

/-! The actual special equal-angular-potential thermal row (2306.05463
App. E, E.1), in multiplicative theta coordinates with q=a³. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Finset Polynomial

theorem root_neg_removed {n : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w (n+1)) :
    (∏ j ∈ range n, -w^(j+1))=1 := by
  have H := congrArg (Polynomial.eval 0) (X_pow_sub_C_eq_prod hw (by omega : 0<n+1) (one_pow (n+1)))
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,mul_one,zero_pow (by omega : n+1≠0),zero_sub] at H
  rw [Finset.prod_range_succ'] at H
  simp only [pow_zero] at H
  simpa using H.symm

theorem thermal_shift {q a r : ℂ} (Q : ‖q‖<1) (hq : q=a^3)
    (ha : a≠0) (hr : r≠0) :
    theta q (a⁻¹*r) = (-a⁻¹*r)*theta q (a^2*r) := by
  have hq0 : q≠0 := by rw [hq]; exact pow_ne_zero _ ha
  have H : q*(a⁻¹*r)=a^2*r := by rw [hq]; field_simp [ha] <;> ring
  calc
    _ = -(a⁻¹*r)*theta q (q*(a⁻¹*r)) := quasi Q hq0 (mul_ne_zero (inv_ne_zero ha) hr)
    _ = _ := by rw [H]; simp only [neg_mul]

theorem thermal_strip {q a : ℂ} (ha0:a≠0) (ha:‖a‖<1) (hq:q=a^3) :
    ‖q‖<‖a‖ ∧ ‖q‖<‖a^2‖ ∧ ‖a^2‖<1 := by
  rw [hq,norm_pow,norm_pow]
  have hp := norm_pos_iff.mpr ha0
  constructor
  · nlinarith [mul_pos hp (mul_pos hp (sub_pos.mpr ha)),
      mul_pos hp (sub_pos.mpr ha)]
  constructor
  · nlinarith [mul_pos (sq_pos_of_pos hp) (sub_pos.mpr ha)]
  · nlinarith [mul_pos (sub_pos.mpr ha) (by positivity : 0<‖a‖+1)]

theorem shifted_cycle_nonzero {q w z : ℂ} {n : ℕ} (Q : ‖q‖<1)
    (hw : IsPrimitiveRoot w (n+1)) (h1:‖q‖<‖z‖) (h2:‖z‖<1) :
    (∏ j ∈ range n, theta q (z*w^(j+1)))≠0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  have H : ‖z*w^(j+1)‖=‖z‖ := by simp [norm_mul,norm_pow,hw.norm'_eq_one (by omega : n+1≠0)]
  exact theta_open_strip_nonzero Q (by rw [H]; exact h1) (by rw [H]; exact h2)

noncomputable def thermalFactor (q a r : ℂ) : ℂ :=
  theta q (a*r)*theta q (a^2*r⁻¹)/(theta q (a⁻¹*r)*theta q r⁻¹)

noncomputable def thermalRootIndex (q a w : ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin (n+1), ∏ j ∈ univ.erase i, thermalFactor q a (w^j.val/w^i.val)

theorem thermal_row_exact {q a w : ℂ} {n : ℕ} (Q : ‖q‖<1)
    (hw : IsPrimitiveRoot w (n+1)) (ha0:a≠0) (ha:‖a‖<1) (hq:q=a^3) :
    (∏ j ∈ range n, thermalFactor q a (w^(j+1))) =
      a^n * (theta (q^(n+1)) (a^(n+1))/theta q a) /
        ((n+1:ℂ)*(poch (q^(n+1)) (q^(n+1))/poch q q)^2) := by
  have hs := thermal_strip ha0 ha hq
  have hb0 : theta q (a^2)≠0 := theta_open_strip_nonzero Q hs.2.1 hs.2.2
  have ha1 : theta q a≠0 := theta_open_strip_nonzero Q hs.1 ha
  unfold thermalFactor
  simp_rw [thermal_shift Q hq ha0 (pow_ne_zero _ (hw.ne_zero (by omega))), ← inv_pow]
  rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib]
  have Hsign : (∏ j ∈ range n, -a⁻¹*w^(j+1))=(a⁻¹)^n := by
    calc
      _ = ∏ j ∈ range n, a⁻¹*(-w^(j+1)) := by
        apply prod_congr rfl; intro j hj; ring
      _ = _ := by rw [prod_mul_distrib,root_neg_removed hw]; simp
  rw [Hsign,theta_shifted_removed Q hw ha1,
    theta_shifted_removed Q hw.inv hb0,theta_root_removed Q hw.inv,
    theta_shifted_removed Q hw hb0]
  have hnz : theta (q^(n+1)) ((a^2)^(n+1))/theta q (a^2)≠0 := by
    rw [← theta_shifted_removed Q hw hb0]
    exact shifted_cycle_nonzero Q hw hs.2.1 hs.2.2
  have hap := pow_ne_zero n ha0
  let t := theta (q^(n+1)) ((a^2)^(n+1))
  have ht0 : t≠0 := fun he => hnz (by simp [t] at he; simp [he])
  rw [inv_pow]
  field_simp [hnz,hap,hb0,ht0,t] <;> ring

theorem thermal_index_exact {q a w : ℂ} {n : ℕ} (Q : ‖q‖<1)
    (hw : IsPrimitiveRoot w (n+1)) (ha0:a≠0) (ha:‖a‖<1) (hq:q=a^3) :
    thermalRootIndex q a w n =
      a^n * (theta (q^(n+1)) (a^(n+1))/theta q a) *
        (poch q q / poch (q^(n+1)) (q^(n+1)))^2 := by
  unfold thermalRootIndex
  simp_rw [root_row hw,thermal_row_exact Q hw ha0 ha hq]
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hn : (n+1:ℂ)≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hp : poch (q^(n+1)) (q^(n+1))≠0 :=
    poch_q_nonzero (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Q (by omega))
  have hp0 := poch_q_nonzero Q
  field_simp [hn,hp,hp0] <;> ring

#print axioms thermal_index_exact
end AdS5CFT4.Localization.DefectIndexTheta

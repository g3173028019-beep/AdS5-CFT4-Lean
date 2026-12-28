import AdS5CFT4.Localization.DefectThetaThermalPhysical

/-! Exact root-unity thermal holonomy product before imposing equal
angular potentials. This is the literal four-factor structure of
2306.05463 Eq.3.16, not a new contour/saddle assumption. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Finset

noncomputable def genericThermalFactor (q b c d r : ℂ) : ℂ :=
  theta q (b*r)*theta q (c*r⁻¹)/(theta q (d*r)*theta q r⁻¹)

noncomputable def genericThermalIndex (q b c d w : ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin (n+1), ∏ j ∈ univ.erase i,
    genericThermalFactor q b c d (w^j.val/w^i.val)

theorem genericThermal_exact {q b c d w : ℂ} {n : ℕ}
    (Q : ‖q‖<1) (hw : IsPrimitiveRoot w (n+1))
    (hb : theta q b≠0) (hc : theta q c≠0) (hd : theta q d≠0) :
    genericThermalIndex q b c d w n =
      ((theta (q^(n+1)) (b^(n+1))/theta q b) *
       (theta (q^(n+1)) (c^(n+1))/theta q c)) /
      (theta (q^(n+1)) (d^(n+1))/theta q d) *
      (poch q q/poch (q^(n+1)) (q^(n+1)))^2 := by
  unfold genericThermalIndex
  simp_rw [root_row hw,genericThermalFactor,← inv_pow]
  simp_rw [prod_div_distrib,prod_mul_distrib,
    theta_shifted_removed Q hw hb,theta_shifted_removed Q hw.inv hc,
    theta_shifted_removed Q hw hd,theta_root_removed Q hw.inv]
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hn : (n+1:ℂ)≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hp : poch (q^(n+1)) (q^(n+1))≠0 :=
    poch_q_nonzero (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Q (by omega))
  have hp0 := poch_q_nonzero Q
  by_cases hz : theta (q^(n+1)) (d^(n+1))=0
  · simp [hz]
  · field_simp [hn,hp,hp0,hd,hb,hc,hz] <;> ring

noncomputable def genericB (σ τ:ℂ) : ℂ := exp2 ((2*σ-τ+1)/3)
noncomputable def genericC (σ τ:ℂ) : ℂ := exp2 ((σ+τ+2)/3)
noncomputable def genericD (σ τ:ℂ) : ℂ := exp2 ((σ-2*τ-1)/3)

noncomputable def genericPhysicalIndex (σ τ : ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin (n+1), ∏ j ∈ univ.erase i,
    physical σ (uniformHol n j-uniformHol n i+(2*σ-τ+1)/3) *
      physical σ (uniformHol n i-uniformHol n j+(σ+τ+2)/3) /
      (physical σ (uniformHol n j-uniformHol n i+(σ-2*τ-1)/3) *
       physical σ (uniformHol n i-uniformHol n j))

theorem genericPhysical_binding (σ τ : ℂ) (n : ℕ) :
    genericPhysicalIndex σ τ n =
      genericThermalIndex (thermalQ σ) (genericB σ τ) (genericC σ τ) (genericD σ τ) (thermalW n) n := by
  have H (i : Fin (n+1)) : exp2 (uniformHol n i) = thermalW n ^ i.val := by
    unfold uniformHol thermalW
    rw [← exp2_nat_mul]
    congr 1
    ring
  unfold genericPhysicalIndex genericThermalIndex genericThermalFactor
  apply sum_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  let r := thermalW n^j.val/thermalW n^i.val
  have Hr : thermalW n^i.val/thermalW n^j.val = r⁻¹ := by unfold r; rw [inv_div]
  have H1 : exp2 (uniformHol n j-uniformHol n i+(2*σ-τ+1)/3) = genericB σ τ*r := by
    rw [exp2_add,exp2_sub,H,H]
    exact mul_comm _ _
  have H2 : exp2 (uniformHol n i-uniformHol n j+(σ+τ+2)/3) = genericC σ τ*r⁻¹ := by
    rw [exp2_add,exp2_sub,H,H,Hr,mul_comm] <;> rfl
  have H3 : exp2 (uniformHol n j-uniformHol n i+(σ-2*τ-1)/3) = genericD σ τ*r := by
    rw [exp2_add,exp2_sub,H,H]
    exact mul_comm _ _
  have H4 : exp2 (uniformHol n i-uniformHol n j) = r⁻¹ := by
    rw [exp2_sub,H,H,Hr]
  unfold physical
  rw [H1,H2,H3,H4] <;> rfl

theorem genericPhysical_exact {σ τ : ℂ} (h : 0<σ.im) (n : ℕ)
    (hb : theta (thermalQ σ) (genericB σ τ)≠0)
    (hc : theta (thermalQ σ) (genericC σ τ)≠0)
    (hd : theta (thermalQ σ) (genericD σ τ)≠0) :
    genericPhysicalIndex σ τ n =
      ((theta ((thermalQ σ)^(n+1)) ((genericB σ τ)^(n+1))/theta (thermalQ σ) (genericB σ τ)) *
       (theta ((thermalQ σ)^(n+1)) ((genericC σ τ)^(n+1))/theta (thermalQ σ) (genericC σ τ))) /
      (theta ((thermalQ σ)^(n+1)) ((genericD σ τ)^(n+1))/theta (thermalQ σ) (genericD σ τ)) *
      (poch (thermalQ σ) (thermalQ σ)/poch ((thermalQ σ)^(n+1)) ((thermalQ σ)^(n+1)))^2 := by
  rw [genericPhysical_binding]
  exact genericThermal_exact (qmag h) (thermal_primitive n) hb hc hd

#print axioms genericPhysical_exact
end AdS5CFT4.Localization.DefectIndexTheta

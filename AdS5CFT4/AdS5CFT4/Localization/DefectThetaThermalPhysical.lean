import AdS5CFT4.Localization.DefectThetaThermalCycle

/-! Bind the genuine multiplicative finite-rank formula to the literal
additive holonomies and thermal index in 2306.05463 E.1. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Finset

theorem exp2_nat_mul (z : ℂ) (m : ℕ) : exp2 ((m:ℂ)*z)=(exp2 z)^m := by
  induction m with
  | zero => simp [exp2]
  | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,exp2_add,ih,pow_succ]

theorem exp2_one : exp2 1=1 := by
  unfold exp2
  rw [mul_one]
  exact Complex.exp_two_pi_mul_I

noncomputable def thermalQ (σ : ℂ) : ℂ := exp2 σ
noncomputable def thermalA (σ : ℂ) : ℂ := exp2 ((σ+1)/3)
noncomputable def thermalW (n : ℕ) : ℂ := exp2 (1/(n+1:ℂ))

theorem thermal_primitive (n : ℕ) : IsPrimitiveRoot (thermalW n) (n+1) := by
  unfold thermalW exp2
  convert Complex.isPrimitiveRoot_exp (n+1) (by omega) using 1 <;> push_cast <;> ring

theorem thermal_cube (σ : ℂ) : thermalQ σ = (thermalA σ)^3 := by
  unfold thermalQ thermalA
  rw [← exp2_nat_mul]
  have H : (3:ℂ)*((σ+1)/3)=σ+1 := by ring
  norm_num at *
  rw [H,exp2_add,exp2_one,mul_one]

theorem thermalA_norm_lt {σ : ℂ} (h : 0<σ.im) : ‖thermalA σ‖<1 := by
  unfold thermalA
  rw [exp2_norm,Real.exp_lt_one_iff]
  norm_num [Complex.div_im,Complex.add_im,Complex.add_re]
  nlinarith [mul_pos Real.pi_pos h]

noncomputable def uniformHol (n : ℕ) (i : Fin (n+1)) : ℂ := (i.val:ℂ)/(n+1:ℂ)

noncomputable def thermalPhysicalIndex (σ : ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin (n+1), ∏ j ∈ univ.erase i,
    physical σ (uniformHol n j-uniformHol n i+(σ+1)/3) *
      physical σ (uniformHol n i-uniformHol n j+(2*σ+2)/3) /
      (physical σ (uniformHol n j-uniformHol n i-(σ+1)/3) *
       physical σ (uniformHol n i-uniformHol n j))

theorem thermalPhysical_binding (σ : ℂ) (n : ℕ) :
    thermalPhysicalIndex σ n = thermalRootIndex (thermalQ σ) (thermalA σ) (thermalW n) n := by
  have H (i : Fin (n+1)) : exp2 (uniformHol n i) = thermalW n ^ i.val := by
    unfold uniformHol thermalW
    rw [← exp2_nat_mul]
    congr 1
    ring
  have Ha : exp2 ((2*σ+2)/3) = thermalA σ ^ 2 := by
    unfold thermalA
    rw [← exp2_nat_mul]
    congr 1
    norm_num
    ring
  unfold thermalPhysicalIndex thermalRootIndex thermalFactor
  apply sum_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  let r := thermalW n^j.val/thermalW n^i.val
  have hwi := pow_ne_zero i.val ((thermal_primitive n).ne_zero (by omega))
  have hwj := pow_ne_zero j.val ((thermal_primitive n).ne_zero (by omega))
  have Hr : thermalW n^i.val/thermalW n^j.val = r⁻¹ := by
    unfold r
    rw [inv_div]
  have H1 : exp2 (uniformHol n j-uniformHol n i+(σ+1)/3) = thermalA σ*r := by
    rw [exp2_add,exp2_sub,H,H]
    exact mul_comm _ _
  have H2 : exp2 (uniformHol n i-uniformHol n j+(2*σ+2)/3) = (thermalA σ)^2*r⁻¹ := by
    rw [exp2_add,exp2_sub,H,H,Ha,Hr,mul_comm]
  have H3 : exp2 (uniformHol n j-uniformHol n i-(σ+1)/3) = (thermalA σ)⁻¹*r := by
    rw [exp2_sub,exp2_sub,H,H]
    change r/thermalA σ = _
    rw [div_eq_mul_inv,mul_comm]
  have H4 : exp2 (uniformHol n i-uniformHol n j) = r⁻¹ := by
    rw [exp2_sub,H,H,Hr]
  unfold physical
  rw [H1,H2,H3,H4] <;> rfl

theorem thermalPhysical_exact {σ : ℂ} (h : 0<σ.im) (n : ℕ) :
    thermalPhysicalIndex σ n =
      (thermalA σ)^n * (theta ((thermalQ σ)^(n+1)) ((thermalA σ)^(n+1))/theta (thermalQ σ) (thermalA σ)) *
        (poch (thermalQ σ) (thermalQ σ) / poch ((thermalQ σ)^(n+1)) ((thermalQ σ)^(n+1)))^2 := by
  rw [thermalPhysical_binding]
  exact thermal_index_exact (qmag h) (thermal_primitive n) (exp2_ne _) (thermalA_norm_lt h) (thermal_cube σ)

#print axioms thermalPhysical_exact
end AdS5CFT4.Localization.DefectIndexTheta

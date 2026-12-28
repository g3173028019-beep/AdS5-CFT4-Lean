import AdS5CFT4.Localization.AnisotropicWilsonLimit
/-! Genuine finite positive sum of anisotropic exponential insertions:
its fixed-rank log slope is the maximum squared color-weight slope.
All representation multiplicities remain in the finite sum. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnisotropicWilson

theorem finite_slope{ι:Type*}[Fintype ι][Nonempty ι]{N:ℕ}(h:ι→cartan N):
    Tendsto (fun t:ℝ↦log (∑a:ι,sourceIntegral (scaled (h a) t))/t^2) atTop
      (𝓝 ((univ:Finset ι).sup' univ_nonempty (fun a↦lengthSq (h a)/2))):=by
  classical
  let M:ℝ→ℝ:=fun t↦(univ:Finset ι).sup' univ_nonempty
    (fun a↦log (sourceIntegral (scaled (h a) t))/t^2)
  let R:ℝ:=(univ:Finset ι).sup' univ_nonempty (fun a↦lengthSq (h a)/2)
  have L:Tendsto M atTop (𝓝 R):=
    Tendsto.finset_sup'_nhds_apply univ_nonempty (fun a _↦source_slope (h a))
  have I:Tendsto (fun t:ℝ↦log (Fintype.card ι:ℝ)/t^2) atTop (𝓝 0):=by
    simpa only [inv_pow,div_eq_mul_inv,mul_zero,zero_pow (by norm_num:2≠0)] using
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul (log (Fintype.card ι:ℝ))
  have U:=L.add I
  simp only [add_zero] at U
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t T
    apply Finset.sup'_le
    intro a A
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply log_le_log (MagneticPositivity.electric_positive _)
    exact single_le_sum (fun j _↦(MagneticPositivity.electric_positive _).le) A
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t T
    have C:0<(Fintype.card ι:ℝ):=by exact_mod_cast Fintype.card_pos
    have S:0<∑a:ι,sourceIntegral (scaled (h a) t):=
      sum_pos (fun _ _↦MagneticPositivity.electric_positive _) univ_nonempty
    have A:∑a:ι,sourceIntegral (scaled (h a) t)≤(Fintype.card ι:ℝ)*exp (M t*t^2):=by
      have B:∀a:ι,sourceIntegral (scaled (h a) t)≤exp (M t*t^2):=by
        intro a
        apply (log_le_iff_le_exp (MagneticPositivity.electric_positive _) ).mp
        apply (div_le_iff₀ (sq_pos_of_pos T)).mp
        exact le_sup' (fun i:ι↦log (sourceIntegral (scaled (h i) t))/t^2) (mem_univ a)
      calc
        _ ≤ ∑_a:ι,exp (M t*t^2) := sum_le_sum (fun a _↦B a)
        _ = _ := by simp [nsmul_eq_mul]
    have E:=log_le_log S A
    rw [log_mul C.ne' (exp_ne_zero _),log_exp] at E
    apply (div_le_iff₀ (sq_pos_of_pos T)).2
    have D:(M t+log (Fintype.card ι:ℝ)/t^2)*t^2=log (Fintype.card ι:ℝ)+M t*t^2:=by field_simp [T.ne'] <;> ring
    simpa only [Pi.add_apply,D] using E

theorem finite_slope_normalized{ι:Type*}[Fintype ι][Nonempty ι]{N:ℕ}(h:ι→cartan N)(d:ℝ)(D:0<d):
    Tendsto (fun t:ℝ↦log ((∑a:ι,sourceIntegral (scaled (h a) t))/d)/t^2) atTop
      (𝓝 ((univ:Finset ι).sup' univ_nonempty (fun a↦lengthSq (h a)/2))):=by
  have I:Tendsto (fun t:ℝ↦log d/t^2) atTop (𝓝 0):=by
    simpa only [inv_pow,div_eq_mul_inv,mul_zero,zero_pow (by norm_num:2≠0)] using
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul (log d)
  have T:=(finite_slope h).sub I
  simp only [sub_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t P
  have S:0<∑a:ι,sourceIntegral (scaled (h a) t):=
    sum_pos (fun _ _↦MagneticPositivity.electric_positive _) univ_nonempty
  rw [log_div S.ne' D.ne']
  ring

#print axioms finite_slope
#print axioms finite_slope_normalized
end AdS5CFT4.Localization.AnisotropicWilson

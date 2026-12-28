import AdS5CFT4.Moduli.D3StringJunctionCorner
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Real one-sided variation out of a collapsed three-leg junction.
No assumed zero force at the degenerate leg: its length contributes
the actual one-sided derivative of the norm cusp. If the other two
tensions dominate, the selected corner energy strictly decreases along
the genuine R^6 resultant direction at every sufficiently small
positive displacement. -/
noncomputable section
namespace AdS5CFT4.Moduli.Junction
open Set Filter
open scoped RealInnerProductSpace Topology BigOperators

theorem norm_line_derivative {d : D3Transverse} (dn : d ≠ 0) (w : D3Transverse) :
    HasDerivAt (fun t : ℝ ↦ ‖d-t • w‖) (-⟪d,w⟫/‖d‖) 0 := by
  have hp := norm_pos_iff.mpr dn
  have E : (fun t : ℝ ↦ ‖d-t • w‖) =
    fun t : ℝ ↦ Real.sqrt (‖d‖^2-2*t*⟪d,w⟫+t^2*‖w‖^2) := by
    funext t
    rw [←Real.sqrt_sq (norm_nonneg (d-t • w)),norm_sub_sq_real,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    congr 1
    ring
  rw [E]
  have P := ((hasDerivAt_id (0:ℝ)).const_mul (-2*⟪d,w⟫)).const_add (‖d‖^2)
  have Q := (hasDerivAt_pow 2 (0:ℝ)).const_mul (‖w‖^2)
  have D : HasDerivAt
      (fun t : ℝ ↦ ‖d‖^2-2*t*⟪d,w⟫+t^2*‖w‖^2) (-2*⟪d,w⟫) 0 := by
    convert P.fun_add Q using 1
    · funext t;simp;ring
    · norm_num
  have W := D.sqrt (by simpa using dn)
  simpa [Real.sqrt_sq (norm_nonneg d),div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using
    W.congr_deriv (by simp [Real.sqrt_sq (norm_nonneg d)];field_simp [hp.ne'])

def smoothCorner (T : Fin 3 → ℝ) (a : Fin 3 → D3Transverse)
    (w : D3Transverse) (t : ℝ) : ℝ :=
  T 0*t*‖w‖ + T 1*‖(a 1-a 0)-t • w‖ + T 2*‖(a 2-a 0)-t • w‖

theorem smoothCorner_agrees (T : Fin 3 → ℝ) (a : Fin 3 → D3Transverse)
    (w : D3Transverse) {t : ℝ} (ht : 0 ≤ t) :
    weightedLength T a (a 0+t • w) = smoothCorner T a w t := by
  unfold weightedLength smoothCorner
  rw [Fin.sum_univ_three]
  have H(i : Fin 3):a i-(a 0+t • w)=(a i-a 0)-t • w:=by abel
  simp only [H,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem corner_right_variation (T : Fin 3 → ℝ)
    (a : Fin 3 → D3Transverse) (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0)
    (w : D3Transverse) :
    HasDerivWithinAt (fun t : ℝ ↦ weightedLength T a (a 0+t • w))
      (T 0*‖w‖-⟪atVertexForce T a,w⟫) (Ici 0) 0 := by
  have L := (hasDerivAt_id (0:ℝ)).const_mul (T 0*‖w‖)
  have P := (norm_line_derivative (sub_ne_zero.mpr h1) w).const_mul (T 1)
  have Q := (norm_line_derivative (sub_ne_zero.mpr h2) w).const_mul (T 2)
  have D : HasDerivAt (smoothCorner T a w)
      (T 0*‖w‖-⟪atVertexForce T a,w⟫) 0 := by
    convert (L.fun_add P).fun_add Q using 1
    · funext t;simp [smoothCorner];ring
    · rw [atVertexForce,inner_add_left,real_inner_smul_left,real_inner_smul_left]
      simp;ring
  exact D.hasDerivWithinAt.congr_of_mem (fun t ht ↦ smoothCorner_agrees T a w ht)
    (by simp)

theorem corner_actual_descent (T : Fin 3 → ℝ) (hT : 0 ≤ T 0)
    (a : Fin 3 → D3Transverse) (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0)
    (hwall : T 0 < ‖atVertexForce T a‖) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      weightedLength T a (a 0+t • atVertexForce T a) < weightedLength T a (a 0) := by
  let w := atVertexForce T a
  have D := corner_right_variation T a h1 h2 w
  have N:0 < ‖w‖ := lt_of_le_of_lt hT hwall
  have neg : T 0*‖w‖-⟪atVertexForce T a,w⟫ < 0 := by
    change T 0*‖w‖-⟪w,w⟫ < 0
    rw [real_inner_self_eq_norm_sq]
    nlinarith [mul_pos (sub_pos.mpr hwall) N]
  have S := hasDerivWithinAt_iff_tendsto_slope.mp D
  have seteq : Ici (0:ℝ) \ {(0:ℝ)} = Ioi 0 := by ext t;simp
  rw [seteq] at S
  filter_upwards [self_mem_nhdsWithin,S.eventually_lt_const neg] with t (ht:0<t) H
  have H' : (weightedLength T a (a 0+t • w)-weightedLength T a (a 0))/t < 0 := by
    simpa [slope,smul_eq_mul,div_eq_inv_mul] using H
  exact sub_neg.mp (by simpa using (div_lt_iff₀ ht).mp H')

#print axioms norm_line_derivative
#print axioms corner_right_variation
#print axioms corner_actual_descent
end AdS5CFT4.Moduli.Junction

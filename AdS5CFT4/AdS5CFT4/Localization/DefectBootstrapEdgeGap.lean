import AdS5CFT4.Localization.DefectBootstrapEdgeSeries
import AdS5CFT4.Localization.DefectBootstrapGapBound
/-! The actual long-block cone has a quantitative large-dimension edge
limit. Combining its measured moment bound with both physical integrated
Ward constraints gives a dimension-gap bound requiring no quadrature or
external numerical QSC spectrum. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

lemma H_weight_int{a:ℝ}(A:1<a){w:ℝ→ℝ}(W:Integrable w μ):
    Integrable (fun x=>w x*H a x) μ:=by
  apply (W.abs.const_mul (H a (1/2))).mono'
    (W.aestronglyMeasurable.mul (H_measurable _).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  have E:=H_half_bounds A X.1.le X.2.le
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (zero_le_one.trans E.1)]
  calc
    _≤|w x| * H a (1/2):=mul_le_mul_of_nonneg_left E.2 (abs_nonneg _)
    _=_:=by ring

lemma weight_edge_bound{x:ℝ}(X:0<x)(Y:x<1/2):
    weight x-3≤2*(1-2*x)^2/x:=by
  have P:0<1-x:=by linarith
  have E:weight x-3=(1-2*x)^2/(x*(1-x)):=by
    unfold weight
    field_simp [X.ne',P.ne']
    <;>ring
  rw [E]
  apply (div_le_div_iff₀ (mul_pos X P) X).2
  have L:=mul_nonneg (sq_nonneg (1-2*x)) (show 0≤2*(1-x)-1 by linarith)
  nlinarith only [mul_nonneg L X.le]

lemma I2_edge_relation{a:ℝ}(A:1<a):
    I2 a=(∫x,low a x*H a x ∂μ)/(a-1):=by
  rw [I2,←integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  rw [K2_actual X.1,low]
  ring

lemma residual_compare{a:ℝ}(A:1<a):
    -I1 a-3*I2 a ≤ 2/(a-1)*(∫x,edge3 a x*H a x ∂μ):=by
  have I:=((K1_int A).neg.sub ((K2_int A).const_mul 3))
  have J:Integrable (fun x=>2/(a-1)*(edge3 a x*H a x)) μ:=
    (H_weight_int A (edge3_int A)).const_mul _
  have M: (∫x,(-K1 a x)-3*K2 a x ∂μ) ≤ ∫x,2/(a-1)*(edge3 a x*H a x) ∂μ:=by
    apply integral_mono_ae I J
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    have P:=mul_le_mul_of_nonneg_right (weight_edge_bound X.1 X.2) (K2_pos A X.1 X.2).le
    change -K1 a x-3*K2 a x ≤ 2/(a-1)*(edge3 a x*H a x)
    rw [K1_weight X.1 (by linarith [X.2])]
    calc
      _=(weight x-3)*K2 a x:=by ring
      _≤_:=P.trans_eq (by
        rw [K2_actual X.1,edge3,show a-1=a-2+1 by ring,rpow_add X.1,rpow_one]
        field_simp [X.1.ne',show a-2+1≠0 by linarith]
        <;>ring)
  have F:=integral_sub (K1_int A).neg ((K2_int A).const_mul 3)
  simp only [Pi.sub_apply,Pi.neg_apply,integral_const_mul,integral_neg] at F
  rw [F,integral_const_mul] at M
  exact M

theorem actual_edge_bound{a:ℝ}(A:1<a):
    blockRatio a-3≤24/((a-1)*(a+2)):=by
  have B:0<a-1:=by linarith
  have F:0<I2 a:=I2_positive A
  have P:=mul_le_mul_of_nonneg_left (measured_edge_compare A) (by positivity:0≤2/(a-1))
  have H: -I1 a-3*I2 a≤24/((a-1)*(a+2))*I2 a:=(residual_compare A).trans
    (P.trans_eq (by rw [I2_edge_relation A,edgeCap];ring))
  unfold blockRatio
  have E:(-I1 a)/I2 a-3=(-I1 a-3*I2 a)/I2 a:=by
    field_simp [F.ne']
    <;>ring
  rw [E]
  exact (div_le_iff₀ F).2 H

theorem physical_explicit_gap(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0≤a i)
    (S1:Summable (fun i=>a i*(-I1 (δ i))))(S2:Summable (fun i=>a i*I2 (δ i)))
    (P:∃i,0<a i){d B C F:ℝ}(D0:1<d)(G:∀i,0<a i→d ≤ δ i)
    (H1:rhs1 B C F=spectral1 δ a)(H2:rhs2 B C F= -spectral2 δ a):
    (d-1)*(d+2) ≤ 24/(rhs1 B C F/(-rhs2 B C F)-3):=by
  have H:=physical_gap_constraint δ a D A S1 S2 P D0 G H1 H2
  have Q:0<rhs1 B C F/(-rhs2 B C F)-3:=by linarith [H.1]
  have R:rhs1 B C F/(-rhs2 B C F)-3 ≤ 24/((d-1)*(d+2)):=
    (sub_le_sub_right H.2 3).trans (actual_edge_bound D0)
  apply (le_div_iff₀ Q).2
  have E:0<(d-1)*(d+2):=by positivity
  have Z:=(le_div_iff₀ E).1 R
  linarith only [Z,mul_comm (rhs1 B C F/(-rhs2 B C F)-3) ((d-1)*(d+2))]

#print axioms actual_edge_bound
#print axioms physical_explicit_gap
end AdS5CFT4.Localization.DefectBootstrap

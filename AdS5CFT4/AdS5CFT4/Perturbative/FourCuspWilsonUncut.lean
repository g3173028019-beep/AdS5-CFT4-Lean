import AdS5CFT4.Perturbative.FourCuspWilsonShape
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # No residual regulator in the opposite-edge exchange

The two individual opposite-edge integrals exist absolutely, not merely as
a cancellation under a common cutoff; the fitted shape is the difference
of their actual integrals. The adjacent null cusps are a separate UV term. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Wilson
open Real Set MeasureTheory Filter
open scoped Topology Interval
set_option linter.unusedSimpArgs false

theorem one_meas (h : ℝ) : Measurable (oneEdge h) :=by
  have E : oneEdge h=(fun t=>if t=0 then 1 else (1+exp h)*xcoord h t*t/(exp t-1)):=by
    funext t;split_ifs with H
    · simpa [H] using edge_at_zero h
    · exact inner_eq h t H
  rw [E];apply Measurable.ite (measurableSet_singleton 0) measurable_const;unfold xcoord;fun_prop

theorem flip (h t : ℝ) : oneEdge h (-t)=oneEdge (-h) t :=by
  by_cases T : t=0
  · simp [T,edge_at_zero]
  rw [inner_eq _ _ (neg_ne_zero.mpr T),inner_eq _ _ T]
  have N : exp t-1≠0:=sub_ne_zero.mpr (fun k=>T (Real.exp_injective (k.trans exp_zero.symm)))
  have M : exp (-t)-1≠0:=sub_ne_zero.mpr (fun k=>T (neg_eq_zero.mp (Real.exp_injective (k.trans exp_zero.symm))))
  unfold xcoord;field_simp [N,M];simp only [exp_neg];field_simp;ring

theorem positive_bound (h : ℝ) {t : ℝ} (T : 0<t) :
    0≤oneEdge h t ∧ oneEdge h t≤(1+exp h)*exp (-(t/2)) :=by
  have D : 0<exp t-1:=by linarith [(one_lt_exp_iff.mpr T)]
  have X : xcoord h t<1:=(div_lt_one (by positivity)).mpr (by linarith [exp_pos h])
  have x0 : 0<xcoord h t:=by unfold xcoord;positivity
  have U : (exp t-1)*exp (-(t/2))=2*sinh (t/2):=by
    have V : exp t=exp (t/2)*exp (t/2):=by rw [←exp_add];congr 1;ring
    rw [Real.sinh_eq,V,exp_neg];field_simp <;>ring
  have W : t≤(exp t-1)*exp (-(t/2)):=by rw [U];linarith [Real.self_le_sinh_iff.mpr (show 0≤t/2 by positivity)]
  rw [inner_eq _ _ T.ne'];refine ⟨by positivity,(div_le_iff₀ D).mpr ?_⟩
  calc _≤(1+exp h)*1*t:=by gcongr
       _≤(1+exp h)*(exp t-1)*exp (-(t/2)):=by simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left W (show 0≤1+exp h by positivity)
       _=_:=by ring

theorem one_integrable (h : ℝ) : Integrable (oneEdge h) :=by
  have P (b : ℝ) : IntegrableOn (oneEdge b) (Ioi 0):=by
    have I:= (integrableOn_exp_mul_Ioi (a:=(-1/2:ℝ)) (by norm_num) 0).const_mul (1+exp b)
    apply I.mono' (one_meas b).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0))] with x X
    obtain ⟨N,Q⟩:=positive_bound b X;rw [Real.norm_eq_abs,abs_of_nonneg N]
    exact Q.trans_eq (by congr 2;ring)
  have L : IntegrableOn (oneEdge h) (Iic 0):=by
    have I:=(integrableOn_exp_mul_Iic (a:=(1/2:ℝ)) (by norm_num) 0).const_mul (1+exp (-h))
    apply I.mono' (one_meas h).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iic (a:=0))] with x X
    change x≤0 at X
    rcases lt_or_eq_of_le X with q|q
    · obtain ⟨N,U⟩:=positive_bound (-h) (show 0< -x by linarith)
      rw [show oneEdge h x=oneEdge (-h) (-x) by simpa using flip h (-x),Real.norm_eq_abs,abs_of_nonneg N]
      exact U.trans_eq (by congr 2;ring)
    · rw [q,edge_at_zero];simp;positivity
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ))]
  exact L.union (P h)

theorem full_exchange (h : ℝ) :
    (∫t,oneEdge h t)-(∫t,oneEdge 0 t)=h^2/2 :=by
  have A : Tendsto (fun R : ℝ=>h/2+R) atTop atTop:=tendsto_atTop_add_const_left atTop _ tendsto_id
  have B : Tendsto (fun R : ℝ=>h/2-R) atTop atBot:=by simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop (h/2) (tendsto_neg_atTop_atBot (G:=ℝ))
  have I:=intervalIntegral_tendsto_integral ((one_integrable h).sub (one_integrable 0)) B A
  simp only [Pi.sub_apply] at I
  rw [integral_sub (one_integrable h) (one_integrable 0)] at I
  exact tendsto_nhds_unique I (real_shape h)

end AdS5CFT4.Perturbative.FourCusp.Wilson
#print axioms AdS5CFT4.Perturbative.FourCusp.Wilson.full_exchange

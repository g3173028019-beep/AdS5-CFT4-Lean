import AdS5CFT4.Moduli.SphereChargedHagedorn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! The free charged Hagedorn curve decreases in physical
temperature as |μ_R|L increases. Its inverse temperature
diverges on approach to the finite-N Bose bound. These are
distinct singularities: the individual lowest charged boson
reaches unit fugacity only at the endpoint |χ|=1. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Filter Set Finset
open scoped Topology

def criticalB(χ:ℝ):ℝ:=if H:|χ|<1 then Classical.choose (charged_hagedorn_unique H).exists else 0
theorem criticalB_spec{χ:ℝ}(H:|χ|<1):0 < criticalB χ ∧ total (criticalB χ) χ=1:=by
  unfold criticalB
  rw [dif_pos H]
  exact Classical.choose_spec (charged_hagedorn_unique H).exists

theorem total_abs_strict{b χ ψ:ℝ}(bp:0<b)(H:|χ| < |ψ|):total b χ<total b ψ:=by
  rw [total_formula bp,total_formula bp]
  have A:|b*χ| < |b*ψ|:=by rw [abs_mul,abs_mul,abs_of_pos bp];exact mul_lt_mul_of_pos_left H bp
  have B:|2*(b*χ)| < |2*(b*ψ)|:=by
    have E:=mul_lt_mul_of_pos_left A (by norm_num:0<(2:ℝ))
    simpa only [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))] using E
  have C:weight2 (b*χ)<weight2 (b*ψ):=by
    have E:=cosh_lt_cosh.mpr B
    rw [cosh_eq,cosh_eq] at E
    unfold weight2
    simp only [neg_mul]
    linarith
  have D:weight1 (b*χ)<weight1 (b*ψ):=by
    have E:=cosh_lt_cosh.mpr A
    rw [cosh_eq,cosh_eq] at E
    unfold weight1
    linarith
  have Y:0<exp (-b):=exp_pos _
  have Q:0<1-exp (-b)^2:=sub_pos.mpr (pow_lt_one₀ Y.le (exp_lt_one_iff.mpr (neg_lt_zero.mpr bp)) (by decide:2≠0))
  have S:0<scalarTrace (exp (-b)):=by unfold scalarTrace;positivity
  have F:0<fermiTrace (exp (-b)):=by unfold fermiTrace;positivity
  unfold totalFormula
  linarith [mul_lt_mul_of_pos_right C S,mul_lt_mul_of_pos_right D F]

theorem critical_inverse_temperature_rises{χ ψ:ℝ}(H:|χ| < |ψ|)(P:|ψ|<1):
    criticalB χ<criticalB ψ:=by
  have Q:|χ|<1:=H.trans P
  have B:=criticalB_spec Q
  have C:=criticalB_spec P
  have I:=total_abs_strict B.1 H
  rw [B.2] at I
  by_contra! E
  rcases eq_or_lt_of_le E with eq|lt
  · rw [←eq,C.2] at I
    exact (lt_irrefl _ I)
  · have J:total (criticalB χ) ψ<total (criticalB ψ) ψ:=total_strictAnti P C.1 B.1 lt
    rw [C.2] at J
    linarith

theorem total_critical_Bose_endpoint{b:ℝ}(bp:0<b):1<total b 1:=by
  have H:=actual_species_sum (χ:=1) bp
  have L:=H.summable.le_tsum 0 (fun j _=>speciesTrace_nonneg b 1 j)
  rw [H.tsum_eq] at L
  apply lt_of_lt_of_le _ L
  have Q:1 < speciesTrace b 1 0:=by
    unfold speciesTrace
    have E:deg 0 2*fug b 1 0 2=1:=by norm_num [deg,fug,gap,seedE2,r2]
    have K:0<deg 0 1*fug b 1 0 1:=mul_pos (deg_pos _ _) (exp_pos _)
    have M:(deg 0 2*fug b 1 0 2+deg 0 1*fug b 1 0 1)≤∑i:Fin 6,deg 0 i*fug b 1 0 i:=by
      have J: ({2,1}:Finset (Fin 6))⊆Finset.univ:=Finset.subset_univ _
      have R:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i:Fin 6=>deg 0 i*fug b 1 0 i) J (fun i _ _=>mul_nonneg (deg_pos 0 i).le (exp_pos _).le)
      simpa using R
    linarith
  exact Q

theorem total_charge_continuous{b:ℝ}(bp:0<b):Continuous (fun χ=>total b χ):=by
  have E:(fun χ=>total b χ)=(fun χ=>totalFormula b χ):=funext (fun χ=>total_formula bp)
  rw [E]
  unfold totalFormula weight1 weight2
  fun_prop

theorem critical_curve_Bose_limit:
    Tendsto criticalB (𝓝[<] (1:ℝ)) atTop:=by
  apply tendsto_atTop.mpr
  intro R
  let B:=max (R+1) 1
  have bp:0<B:=zero_lt_one.trans_le (le_max_right _ _)
  have RB:R<B:=(lt_add_of_pos_right R zero_lt_one).trans_le (le_max_left _ _)
  have P:=total_critical_Bose_endpoint bp
  have C:ContinuousAt (fun χ=>total B χ) 1:=(total_charge_continuous bp).continuousAt
  have L:∀ᶠ χ:ℝ in 𝓝 1,1<total B χ:=C (Ioi_mem_nhds P)
  filter_upwards [L.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with χ hχ A
  have Q:|χ|<1:=by simpa [abs_of_pos A.1] using A.2
  have H:=criticalB_spec Q
  have B_lt:B<criticalB χ:=by
    by_contra! E
    rcases eq_or_lt_of_le E with eq|lt
    · rw [←eq,H.2] at hχ
      exact (lt_irrefl _ hχ)
    · have J:total B χ<total (criticalB χ) χ:=total_strictAnti Q H.1 bp lt
      rw [H.2] at J
      linarith
  exact (RB.trans B_lt).le

#print axioms critical_inverse_temperature_rises
#print axioms critical_curve_Bose_limit
end AdS5CFT4.Moduli.ChargedLetters

import AdS5CFT4.Localization.IndexHaarMultiPower
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute product summation for finitely many actual winding occupation
numbers. This is used both for the integrand exponential and the uniform
geometric majorant; no independence of finite-rank traces is assumed. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset

theorem finite_series_sum (K:ℕ) (f:Fin K→ℕ→ℝ) (v:Fin K→ℝ)
    (hf:∀ i,HasSum (f i) (v i)) (ha:∀ i,Summable (fun r=>‖f i r‖)) :
    HasSum (fun m:Fin K→ℕ=>∏i:Fin K,f i (m i)) (∏i:Fin K,v i) := by
  induction K with
  | zero =>
    classical
    simpa using (hasSum_fintype (f:=fun _ : Fin 0→ℕ =>(1:ℝ)))
  | succ K ih =>
    let G := fun m:Fin K→ℕ => ∏i:Fin K,f i.succ (m i)
    have H : HasSum G (∏i:Fin K,v i.succ) := ih (fun i=>f i.succ) (fun i=>v i.succ)
      (fun i=>hf i.succ) (fun i=>ha i.succ)
    have Habs : Summable (fun m=>‖G m‖) := by
      have S := (ih (fun i r=>‖f i.succ r‖) (fun i=>∑'r,‖f i.succ r‖)
        (fun i=>(ha i.succ).hasSum) (fun i=>by simpa using ha i.succ)).summable
      simpa [G,norm_prod] using S
    have S := (hf 0).mul H (summable_mul_of_summable_norm (ha 0) Habs)
    let e : (ℕ × (Fin K→ℕ)) ≃ (Fin (K+1)→ℕ) := Fin.consEquiv (fun _=>ℕ)
    have T := e.symm.hasSum_iff.mpr S
    convert T using 1
    · ext m
      rw [Fin.prod_univ_succ]
      rfl
    · exact Fin.prod_univ_succ v

theorem geometric_multi (K:ℕ) (c:Fin K→ℝ) (hc:∀i,|c i|<1) :
    HasSum (fun m:Fin K→ℕ=>∏ i:Fin K,(c i)^(m i)) (∏i:Fin K,(1-c i)⁻¹) := by
  refine finite_series_sum K _ _ ?_ ?_
  · intro i
    exact hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hc i)
  · intro i
    simp_rw [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hc i)

theorem exponential_multi (K:ℕ) (a:Fin K→ℝ) :
    HasSum (fun m:Fin K→ℕ=>∏i:Fin K,(a i)^(m i)/((m i).factorial:ℝ))
      (Real.exp (∑i:Fin K,a i)) := by
  rw [Real.exp_sum]
  refine finite_series_sum K (fun i r=>a i^r/(r.factorial:ℝ)) (fun i=>Real.exp (a i)) ?_ ?_
  · intro i
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a i)
  · intro i
    simpa [norm_div,norm_pow,Real.norm_eq_abs,abs_of_nonneg (show 0≤(_:ℝ) from Nat.cast_nonneg _)]
      using Real.summable_pow_div_factorial |a i|

#print axioms geometric_multi
#print axioms exponential_multi
end AdS5CFT4.Localization.IndexHaarStable

import AdS5CFT4.SUSY.DefectLineTreeLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! The selected lowest-long singlet γ₂ at first order in 1/√λ.
Use two independent checked data: free squared OPE a₂=2/5 from
actual three Gaussian Wick pairings/reduced block, and the true
worldsheet δ12δ34 logarithm -2 from its signed contact integral.
Assumptions: a unique isolated lowest long singlet, smooth first
coupling jet of its weight/dimension/conformal factor, actual
leading regular factor g2H, bounded parametric derivative with
finite limit, and no other contribution at this logarithmic order.
The theorem is a conditional selected OPE dictionary, not a proof
that the whole interacting defect has this isolated spectrum. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.DefectLine.SignAudit
open AdS5CFT4.Localization.DefectQuarticDynamicDictionary

def weighted(a Δ:ℝ→ℝ)(h:ℝ→ℝ→ℝ)(x e:ℝ):ℝ:=a e*x^(Δ e)*h e x
theorem weighted_jet(a Δ:ℝ→ℝ)(h:ℝ→ℝ→ℝ)(a' γ x hp:ℝ)
 (hx:0<x)(ha:HasDerivAt a a' 0)(hΔ:HasDerivAt Δ γ 0)(h2:Δ 0=2)
 (hh:HasDerivAt (fun e=>h e x) hp 0):
 HasDerivAt (weighted a Δ h x)
  ((a'*x^2+a 0*log x*γ*x^2)*h 0 x+a 0*x^2*hp) 0:=by
 have D:=HasDerivAt.const_rpow hx hΔ
 have E:=(ha.mul D).mul hh
 convert E using 1
 · rfl
 · simp only [Pi.mul_apply,h2,Real.rpow_two]
   ring

theorem actual_perturbative_log(a Δ:ℝ→ℝ)(h:ℝ→ℝ→ℝ)(a' γ b:ℝ)(hp:ℝ→ℝ)
 (ha:HasDerivAt a a' 0)(hΔ:HasDerivAt Δ γ 0)(h2:Δ 0=2)
 (hh:∀x∈Ioo (0:ℝ) 1,HasDerivAt (fun e=>h e x) (hp x) 0)
 (h0:∀x∈Ioo (0:ℝ) 1,h 0 x=g2H x)
 (hb:Tendsto hp (𝓝[>] (0:ℝ)) (𝓝 b)):
 Tendsto (fun x:ℝ=>deriv (weighted a Δ h x) 0/(x^2*log x))
  (𝓝[>] (0:ℝ)) (𝓝 (a 0*γ)):=by
 have K:Tendsto (h 0) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  apply actual_g2H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  exact (h0 x hx).symm
 have T1:=(K.const_mul a').mul inv_log_limit
 have T2:=K.const_mul (a 0*γ)
 have T3:=(hb.const_mul (a 0)).mul inv_log_limit
 have E:=(T1.add T2).add T3
 simp only [mul_one,mul_zero,zero_add,add_zero] at E
 apply E.congr'
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
 rw [(weighted_jet a Δ h a' γ x (hp x) hx.1 ha hΔ h2 (hh x hx)).deriv]
 field_simp [hx.1.ne',(log_neg hx.1 hx.2).ne]
 <;>ring

theorem selected_gamma2(a Δ:ℝ→ℝ)(h:ℝ→ℝ→ℝ)(a' γ b:ℝ)(hp rest:ℝ→ℝ)
 (ha:HasDerivAt a a' 0)(hΔ:HasDerivAt Δ γ 0)(h2:Δ 0=2)
 (hh:∀x∈Ioo (0:ℝ) 1,HasDerivAt (fun e=>h e x) (hp x) 0)
 (h0:∀x∈Ioo (0:ℝ) 1,h 0 x=g2H x)
 (hb:Tendsto hp (𝓝[>] (0:ℝ)) (𝓝 b))
 (hFree:Tendsto (fun x:ℝ=>freeRem x/long2Real x) (𝓝[>] (0:ℝ)) (𝓝 (a 0)))
 (hRest:Tendsto (fun x:ℝ=>rest x/(x^2*log x)) (𝓝[>] (0:ℝ)) (𝓝 0))
 (hOPE:∀x∈Ioo (0:ℝ) 1,2*x^2*closed x=deriv (weighted a Δ h x) 0+rest x):
 γ= -5:=by
 have A:a 0=2/5:=tendsto_nhds_unique hFree free_a2
 have E:=(actual_perturbative_log a Δ h a' γ b hp ha hΔ h2 hh h0 hb).add hRest
 rw [add_zero] at E
 have T:Tendsto (fun x:ℝ=>2*x^2*closed x/(x^2*log x)) (𝓝[>] (0:ℝ)) (𝓝 (a 0*γ)):=by
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  rw [←add_div,←hOPE x hx]
 have V:a 0*γ= -2:=tendsto_nhds_unique T tree_log_limit
 rw [A] at V
 linarith

#print axioms weighted_jet
#print axioms actual_perturbative_log
#print axioms selected_gamma2
end AdS5CFT4.SUSY.DefectLine.SignAudit

import AdS5CFT4.Moduli.SphereChargedDeterminant
/-! The finite-letter-cutoff limit of each genuine charged
thermal determinant Fourier cost, separately from the Haar
Abel regulator. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Filter Set Finset
open scoped Topology

theorem charged_general_cost_limit{y γ:ℝ}(hy:0≤y)(y1:y<1)(sg:ℝ):
    Tendsto (fun K:ℕ=>1-(∑j∈range K,bosonShell y γ j)+sg*(∑j∈range K,fermionShell y γ j))
      atTop (𝓝 (1-ZB y γ+sg*ZF y γ)):=by
  obtain ⟨B,F⟩:=actual_charged_trace hy y1 γ
  have LB:Tendsto (fun K:ℕ=>∑j∈range K,bosonShell y γ j) atTop (𝓝 (ZB y γ)):=B.summable.hasSum.tendsto_sum_nat
  have LF:Tendsto (fun K:ℕ=>∑j∈range K,fermionShell y γ j) atTop (𝓝 (ZF y γ)):=F.summable.hasSum.tendsto_sum_nat
  exact ((tendsto_const_nhds (x:=(1:ℝ))).sub LB).add (LF.const_mul sg)

#print axioms charged_general_cost_limit
end AdS5CFT4.Moduli.ChargedLetters

import Mathlib.Analysis.Analytic.Constructions
/-! One real-variable analytic Banach-space-valued function has
an ordinary, geometrically bounded Taylor coefficient sequence,
with its actual HasSum representation. Used for the original
unequal-charge Fuchs coefficient operator. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Finset Filter
open scoped BigOperators Topology NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def oneCoeff(p:FormalMultilinearSeries ℝ ℝ E)(n:ℕ):E:=p n (fun _=>1)
theorem one_coeff_eval(p:FormalMultilinearSeries ℝ ℝ E)(t:ℝ)(n:ℕ):
    p n (fun _=>t)=t^n • oneCoeff p n:=by
  have H:=(p n).map_smul_univ (fun _=>t) (fun _=>1)
  simpa [oneCoeff] using H
theorem one_coeff_norm(p:FormalMultilinearSeries ℝ ℝ E)(n:ℕ):
    ‖oneCoeff p n‖≤‖p n‖:=by
  unfold oneCoeff
  simpa using (p n).le_opNorm (fun _=>1)
theorem analytic_coefficients{f:ℝ→E}{h:ℝ}(H:AnalyticAt ℝ f h):
    ∃c:ℕ→E, c 0=f h∧∃M R:ℝ,0<M∧0<R∧
      (∀n,‖c n‖≤M*R^n)∧∃δ>0,∀t:ℝ,‖t‖<δ→HasSum (fun n=>t^n • c n) (f (h+t)):=by
  obtain ⟨p,r,P⟩:=H
  obtain ⟨ρ,ρ0,ρr⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp P.r_pos
  have pp:(ρ:ENNReal)<p.radius:=ρr.trans_le P.r_le
  have rp:0<(ρ:ℝ):=by exact_mod_cast (ENNReal.coe_pos.mp ρ0)
  obtain ⟨M,MP,B⟩:=p.norm_le_div_pow_of_pos_of_lt_radius (show 0<ρ by exact_mod_cast rp) pp
  let c:=oneCoeff p
  refine ⟨c,?_,M,1/(ρ:ℝ),MP,by positivity,?_,(ρ:ℝ),rp,?_⟩
  · exact P.coeff_zero _
  · intro n
    exact (one_coeff_norm p n).trans ((B n).trans_eq (by rw [div_pow,one_pow,div_eq_mul_inv,one_div]))
  · intro t ht
    have ht' : t ∈ Metric.eball (0:ℝ) r:=by
      rw [Metric.mem_eball,edist_dist,dist_zero_right]
      have E:ENNReal.ofReal ‖t‖<(ρ:ENNReal):=by
        rw [←ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff rp).mpr ht
      exact E.trans ρr
    have S:=P.hasSum ht'
    have EQ:∀n:ℕ,p n (fun _=>t)=t^n • c n:=one_coeff_eval p t
    simpa only [EQ] using S
#print axioms analytic_coefficients
end AdS5CFT4.Gauge.FuchsTaylor

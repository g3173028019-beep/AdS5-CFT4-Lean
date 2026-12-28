import AdS5CFT4.Perturbative.DoubleBoxUVAnalyticPole
/-! The D=7 logarithmic UV coefficient of the standard two-loop
maximal-supergravity four-point double-copy combination. The
sixteen-supercharge gauge-theory D-dimensional graph completion
and maximally-supersymmetric gravitational numerator squaring
are the explicit physical inputs of hep-th/9802162v2 Eq.(4.2).
This checks the scalar loop residues and their actual combination,
not the higher-dimensional double-copy construction itself. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxUV
open Real MeasureTheory Filter Set
open scoped Topology

/-- Every two-line subintegration in the two zero-external-momentum
vacuum topologies is a genuine L1 function of its loop momentum
while the third summed momentum is nonzero. -/
theorem all_pair_patterns(q:E7)(hq:q≠0):
    Integrable (fun p=>innerEdges 3 1 p q) ∧
    Integrable (fun p=>innerEdges 3 3 p q) ∧
    Integrable (fun p=>innerEdges 2 2 p q) ∧
    Integrable (fun p=>innerEdges 2 3 p q):=by
  exact ⟨inner_L1 3 1 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) q hq,
    inner_L1 3 3 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) q hq,
    inner_L1 2 2 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) q hq,
    inner_L1 2 3 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) q hq⟩

-- Source graph sum after its common (κ/2)^6 s t u M_tree factor
-- is stripped. Each channel has two planar and two crossed
-- orientations; their leading vacuum poles do not depend on t.
def amplitudeUV(s t u e:ℝ):ℝ :=
  s^2*(analyticVacuum 3 1 e+analyticVacuum 3 1 e+
       analyticVacuum 2 2 e+analyticVacuum 2 2 e)+
  t^2*(analyticVacuum 3 1 e+analyticVacuum 3 1 e+
       analyticVacuum 2 2 e+analyticVacuum 2 2 e)+
  u^2*(analyticVacuum 3 1 e+analyticVacuum 3 1 e+
       analyticVacuum 2 2 e+analyticVacuum 2 2 e)

theorem actual_gravity_residue(s t u:ℝ):
    Tendsto (fun e=>e*amplitudeUV s t u e) (𝓝[>] (0:ℝ))
      (𝓝 (π/(6*(4*π)^7)*(s^2+t^2+u^2))):=by
  have H:=((planar_pole.add planar_pole).add crossed_pole).add crossed_pole
  have T:=H.const_mul (s^2+t^2+u^2)
  convert T using 2
  ·
    unfold amplitudeUV
    ring
  · field_simp [pi_ne_zero]
    ring

theorem gravity_coefficient_nonzero(s t u:ℝ)(h:s≠0∨t≠0∨u≠0):
    0<π/(6*(4*π)^7)*(s^2+t^2+u^2):=by
  apply mul_pos (by positivity)
  rcases h with H|H|H <;>
    nlinarith [sq_pos_of_ne_zero H,sq_nonneg s,sq_nonneg t,sq_nonneg u]

end AdS5CFT4.Perturbative.DoubleBoxUV
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.all_pair_patterns
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.actual_gravity_residue

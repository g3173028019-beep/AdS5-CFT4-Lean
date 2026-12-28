import AdS5CFT4.Gauge.BlackSingularTide
/-! Cross terms between the two angular normals and the remaining
three-dimensional Lorentzian plane vanish by actual original curvature
components. Consequently the one remaining external screen direction
decouples, and the ordinary Ricci null trace determines its eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped BigOperators
theorem actual_plane_cross_components {u:ℝ}(hu:0<u)(f df ddf:ℝ)(s:Fin 2)(i k j:Fin 3):
    R u f df ddf (transverse s) (along i) (along k) (along j)=0:=by
  fin_cases s <;>fin_cases i <;>fin_cases k <;>fin_cases j <;>
    norm_num [transverse,along,R,conn,D,sum5,symbols,symbolsJet,bracketCoeff,angular,
      Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps] <;>try field_simp [hu.ne'] <;>ring
theorem actual_round_Ricci_trace(F:ℝ→ℝ)(u:ℝ)(i j:Ix):
    roundRicci F u i j=sum5 (fun k=>actualR F u k i k j):=by rfl
theorem physical_cross_zero{μ u a b c:ℝ}(hu:0<u)(s:Fin 2)(Y:Fin 3→ℝ):
    (∑i:Fin 3,∑j:Fin 3,∑k:Fin 3,clockCoeffs a b c i*clockCoeffs a b c j*Y k*
      (u*actualR (F 1 μ) u (transverse s) (along i) (along k) (along j)))=0:=by
  simp_rw [actual_curvature hu (fun _ h=>dF 1 μ h) (ddF 1 μ hu),actual_plane_cross_components hu]
  simp
#print axioms actual_plane_cross_components
#print axioms actual_round_Ricci_trace
#print axioms physical_cross_zero
end AdS5CFT4.Gauge.BlackSingular

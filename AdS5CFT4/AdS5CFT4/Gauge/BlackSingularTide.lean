import AdS5CFT4.Gauge.BlackSingularRiemann
import AdS5CFT4.Gauge.BlackSingularGeodesic
/-! True measured angular-null screen tidal contraction in the
actual Schwarzschild-AdS5 EF metric. The unit screen vectors are
x1/u,x2/u. In the product IIB geometry we restrict to fixed S5
coordinate; mixed product curvature then vanishes (geometry input).
-/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped BigOperators
def transverse(s:Fin 2):Ix:=x (if s=0 then 1 else 2)
def clockCoeffs(a b c:ℝ):Fin 3→ℝ:=![a,b,c]
def measuredTide(μ u a b c:ℝ)(s t:Fin 2):ℝ:=
  ∑i:Fin 3,∑j:Fin 3,clockCoeffs a b c i*clockCoeffs a b c j*
    ((∑l:Fin 3,metric 1 u (F 1 μ u) (transverse s) (x l)*
      actualR (F 1 μ) u (x l) (along i) (transverse t) (along j))/u^2)
theorem actual_screen_metric{u:ℝ}(hu:0<u)(f:ℝ)(s t:Fin 2):
    metric 1 u f (transverse s) (transverse t)/u^2=(if s=t then 1 else 0):=by
  fin_cases s <;>fin_cases t <;>simp [metric,transverse,hu.ne']
theorem actual_screen_orthogonal{u f a b c:ℝ}(s:Fin 2):
    sum5 (fun i=>metric 1 u f (transverse s) i*tangent a b c i)=0:=by
  fin_cases s <;>norm_num [sum5,Fin.sum_univ_three,transverse,metric,tangent]
theorem actual_tide_components {u:ℝ}(hu:0<u)(μ a b c:ℝ)(s t:Fin 2):
    measuredTide μ u a b c s t=
      ∑i:Fin 3,∑j:Fin 3,clockCoeffs a b c i*clockCoeffs a b c j*
        block u (F 1 μ u) (FD 1 μ u) (FDD 1 μ u) s t i j:=by
  unfold measuredTide
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  have H:((∑l:Fin 3,metric 1 u (F 1 μ u) (transverse s) (x l)*
      actualR (F 1 μ) u (x l) (along i) (transverse t) (along j))/u^2)=
      actualR (F 1 μ) u (transverse s) (along i) (transverse t) (along j):=by
    fin_cases s <;>norm_num [transverse,metric,Fin.sum_univ_three] <;>field_simp [hu.ne']
  rw [H,actual_curvature hu (fun _ hr=>dF 1 μ hr) (ddF 1 μ hu)]
  rfl
theorem actual_tidal_matrix {u:ℝ}(hu:0<u)(μ a b c:ℝ)(s t:Fin 2):
    measuredTide μ u a b c s t=
      if s=t then FD 1 μ u/(2*u)*(F 1 μ u*a^2-2*a*b)+(1-F 1 μ u)*c^2 else 0:=by
  rw [actual_tide_components hu]
  by_cases h:s=t
  · subst t
    simp_rw [actual_transverse_same hu]
    simp [expected,clockCoeffs,Fin.sum_univ_three]
    ring
  · simp_rw [actual_transverse_cross hu _ _ _ _ _ h]
    simp [h]
theorem actual_nonradial_null_tide {u μ a b c J:ℝ}(hu:0<u)
    (hN:nullRow u (F 1 μ u) a b c=0)(hJ:angMom u c=J)(s t:Fin 2):
    measuredTide μ u a b c s t=(if s=t then 2*μ*J^2/u^6 else 0):=by
  rw [actual_tidal_matrix hu]
  have E:F 1 μ u*a^2-2*a*b=u^2*c^2:=by unfold nullRow at hN;linarith
  simp_rw [E,←hJ]
  unfold FD F angMom
  split_ifs
  · field_simp [hu.ne'] <;>ring
  · rfl
theorem actual_radial_null_tide {u μ a b:ℝ}(hu:0<u)
    (hN:nullRow u (F 1 μ u) a b 0=0)(s t:Fin 2):
    measuredTide μ u a b 0 s t=0:=by
  rw [actual_nonradial_null_tide hu hN (J:=0) (by simp [angMom])]
  split_ifs <;>simp
#print axioms actual_screen_metric
#print axioms actual_tide_components
#print axioms actual_nonradial_null_tide
#print axioms actual_radial_null_tide
end AdS5CFT4.Gauge.BlackSingular

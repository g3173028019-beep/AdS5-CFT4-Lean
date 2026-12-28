import AdS5CFT4.Localization.LatitudeLocalAreaBridge
import AdS5CFT4.Localization.LatitudeBesselAngular
/-! # Independent planar matrix and polar string local/latitude limit
The matrix-model input of Giombi–Pestun (arXiv:0906.1572, Eq.4.24)
is the normalized selected holomorphic local operator correlator.
Use the standard integer modified-Bessel angular representation;
its common π factor cancels. The Bessel ratio limit is independently
proved by concentration, not a supplied asymptotic expansion.
The bulk input is exclusively the linearized vertex and mode
normalization of that paper, with the actual finite-distance
worldsheet integral already calculated in LatitudeLocalCutoff.
No finite N strong planar interchange or whole 1/8-BPS theory claimed.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeLocalStrongDictionary
open LatitudeLocalAreaBridge LatitudeBesselAngular LatitudeLocalCutoff

def effective(h e lambda:ℝ):ℝ:=lambda*(4*near h e*opposite h e)
def matrixNormalized(h e:ℝ)(J N:ℕ)(lambda:ℝ):ℝ:=
  sqrt lambda*areaWeight h e J N*(I J (sqrt (effective h e lambda))/I 1 (sqrt (effective h e lambda)))

theorem effective_eq {c h e lambda:ℝ}(R:c^2+h^2=1)(E:e^2=1):
    effective h e lambda=lambda*c^2:=by
  unfold effective
  rw [show 4*near h e*opposite h e=4*(near h e*opposite h e) by ring,product_fraction R E]
  ring

theorem actual_matrix_limit {h e:ℝ}(H:h∈Ioo (0:ℝ) 1)(E:e^2=1)(J N:ℕ):
    Tendsto (fun lambda:ℝ ↦matrixNormalized h e J N lambda/sqrt lambda) atTop
      (𝓝 (areaWeight h e J N)):=by
  have P:=positive_fractions H E
  have K:0<4*near h e*opposite h e:=mul_pos (mul_pos (by norm_num) P.1) P.2
  have X:Tendsto (fun lambda:ℝ ↦sqrt (effective h e lambda)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const K)
  have L:=((fixed_ratio J).comp X).const_mul (areaWeight h e J N)
  rw [mul_one] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lambda Q
  unfold matrixNormalized
  change areaWeight h e J N*(I J (sqrt (effective h e lambda))/I 1 (sqrt (effective h e lambda)))=_
  field_simp [(sqrt_pos.2 Q).ne'] <;>ring

theorem independent_limits {c h e:ℝ}(C:c∈Ioo (0:ℝ) 1)(H:h∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1)
    {J N:ℕ}(J0:2≤J)(N0:0<N):
    ∃a:ℝ,(Tendsto (bulkNormalized c h e J N) (𝓝[>] (0:ℝ)) (𝓝 a)) ∧
      (Tendsto (fun lambda:ℝ ↦matrixNormalized h e J N lambda/sqrt lambda) atTop (𝓝 a)) ∧
      a=areaWeight h e J N:=
  ⟨_,actual_area_limit C H R E J0 N0,actual_matrix_limit H E J N,rfl⟩

#print axioms independent_limits
end AdS5CFT4.Localization.LatitudeLocalStrongDictionary

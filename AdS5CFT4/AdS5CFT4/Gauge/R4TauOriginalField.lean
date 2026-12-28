import AdS5CFT4.Gauge.R4TauUVRegular
/-! Actual reconstructed radial field itself satisfies the supplied
order-reduced tensor equation through precisely the selected jet.
The remainder is explicitly divisible by γ² or z³ in the
logarithmic equation; the nonzero field restores the original
linear equation. This is not a finite-γ full solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Set Filter
open scoped Topology
theorem actual_original_field_residual {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    equation γ z u (field γ z u) (deriv (field γ z) u) (deriv (deriv (field γ z)) u)=
      field γ z u/wt u*remainder γ z u:=by
  let φ:=field γ z
  let V:=deriv φ
  have D:HasDerivAt φ (V u) u:=(actual_field_jet hu γ z).differentiableAt.hasDerivAt
  have X:=((actual_UVL_smooth hu.1.le hu.2 γ z).differentiableAt (by simp)).hasDerivAt
  have Y:=((actual_field_jet hu γ z).fun_mul X).congr_of_eventuallyEq (actual_near_field_jet hu γ z)
  have E:HasDerivAt V (deriv V u) u:=Y.differentiableAt.hasDerivAt
  have N:φ u≠0:=Real.exp_ne_zero _
  have p:wt u≠0:=(weight_pos hu).ne'
  have A:=actual_Riccati_from_original hu D E N γ z
  have B:(fun t=>V t/φ t)=ᶠ[𝓝 u](L γ z):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    change deriv (field γ z) t/field γ z t=L γ z t
    rw [(actual_field_jet ht γ z).deriv]
    unfold field
    field_simp [Real.exp_ne_zero]
  have C:(fun t=>wt t*(V t/φ t))=ᶠ[𝓝 u](fun t=>wt t*L γ z t):=B.mono fun t ht=>by
    change wt t*(V t/φ t)=wt t*L γ z t
    change V t/φ t=L γ z t at ht
    rw [ht]
  have T:weightedResidual γ z (fun t=>V t/φ t) u=weightedResidual γ z (L γ z) u:=by
    unfold weightedResidual
    rw [C.deriv_eq,Filter.Eventually.self_of_nhds B]
  rw [T,actual_Riccati_remainder hu γ z] at A
  change equation γ z u (φ u) (V u) (deriv V u)=φ u/wt u*remainder γ z u
  field_simp [N,p] at A ⊢
  linear_combination -A
#print axioms actual_original_field_residual
end AdS5CFT4.Gauge.R4Tau

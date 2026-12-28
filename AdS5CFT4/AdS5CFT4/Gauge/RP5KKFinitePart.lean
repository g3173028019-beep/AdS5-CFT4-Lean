import AdS5CFT4.Gauge.RP5KKEnergyRational
import AdS5CFT4.Gauge.RP5KKRegulatorMath
/-! Actual independent Laurent finite part of the projected
one-loop common-total-energy trace. Physical ε=4t. The divergent
part is pole/(4t²)=249/(512 ε²), exactly half the unprojected
IIB result, and no extra finite subtraction is used.
The conversion from Casimir to Weyl a (and a=c) uses the
supersymmetric g=0 cylinder normalization, stated input
arXiv:1410.3273 Eq.(1.3). No generic 10d determinant/counterterm
uniqueness or full quantum orientifold proof. -/
noncomputable section
namespace AdS5CFT4.Gauge.RP5KK
open Real Filter Set
open scoped Topology
theorem true_remainder_limit:
    Tendsto (fun t:ℝ=>remPoly (cutoff t)/denom (cutoff t)) (𝓝[>] 0) (𝓝 (-109/8192)):=by
  have A:Continuous remPoly:=by unfold remPoly;fun_prop
  have B:Continuous denom:=by unfold denom;fun_prop
  have C:ContinuousAt (fun y:ℝ=>remPoly y/denom y) 1:=
    A.continuousAt.div B.continuousAt (by norm_num [denom])
  have E:=C.tendsto.comp actual_cutoff_limit
  rw [remainder_at_one] at E
  exact E
def regulatedFinite(t:ℝ):ℝ:=totalEnergy (cutoff t)-pole/(4*t^2)
theorem actual_full_energy_finite:
    Tendsto regulatedFinite (𝓝[>] 0) (𝓝 (-3/128)):=by
  have A:=regulator_finite.const_mul pole
  have B:=A.add true_remainder_limit
  have E:pole*(-1/12)+(-109/8192:ℝ)= -3/128:=by norm_num [pole]
  rw [E] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  have C:=actual_cutoff_range ht
  have F:=energy_remainder C.1 C.2
  unfold regulatedFinite
  -- Both expressions are the same convergent regulated trace;
  -- this does not set a finite constant by comparison to CFT.
  linear_combination -F
theorem one_loop_a_finite:
    Tendsto (fun t=>4/3*regulatedFinite t) (𝓝[>] 0) (𝓝 (-1/32)):=by
  have E:=actual_full_energy_finite.const_mul (4/3:ℝ)
  norm_num at E ⊢
  exact E
/-- Previous independent O3 flux/EH and finite-color Weyl
normalization yields a_tree−a_field=1/32 in all four O3 choices
(Localization.OrientifoldFluxDictionary.actual_classical_difference).
Then the actual computed common-energy limit supplies precisely
the missing constant, with the physical supersymmetric E_c→a
identification explicitly assumed. -/
theorem finite_color_matching {tree field:ℝ}(H:tree-field=1/32):
    Tendsto (fun t=>tree+4/3*regulatedFinite t) (𝓝[>] 0) (𝓝 field):=by
  have E:=one_loop_a_finite.const_add tree
  have A:tree+(-1/32:ℝ)=field:=by linarith
  rw [A] at E
  exact E
#print axioms true_remainder_limit
#print axioms actual_full_energy_finite
#print axioms one_loop_a_finite
#print axioms finite_color_matching
end AdS5CFT4.Gauge.RP5KK

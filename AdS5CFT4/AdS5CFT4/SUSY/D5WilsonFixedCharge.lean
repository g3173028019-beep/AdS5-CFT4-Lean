import AdS5CFT4.SUSY.D5WilsonGeometry
import AdS5CFT4.Localization.D5Latitude
/-! Equal *actual* κ condition and independently extremized
D5 fixed-displacement condition. Reuse the existing electric
Legendre exact value and calibrated latitude field; the
supercharge derivation itself did not assume β=cosθ.
The quantized fraction condition is then the same theta law
used in the matrix-model comparison.
-/
noncomputable section
open Real Set
namespace AdS5CFT4.SUSY.D5Wilson
open AdS5CFT4.Localization.D5Flux

theorem fixed_field_iff{θ:ℝ}(hθ:θ∈Ioo (0:ℝ) π)(q:ℝ):
 field θ q=cos θ↔q=balance θ:=by
 constructor
 · intro E
   have H:field θ q=field θ (balance θ):=E.trans (saddle_field hθ).symm
   calc
    _=displacement θ (field θ q):=(electric_legendre_exact hθ q).1.symm
    _=displacement θ (field θ (balance θ)):=by rw [H]
    _=_:=(electric_legendre_exact hθ (balance θ)).1
 · rintro rfl;exact saddle_field hθ

theorem physical_fixed_charge{a b θ α γ δ q:ℝ}(ha:0<a)(hb:0<b)
 (hθ:θ∈Ioo (0:ℝ) π)(hj:0<jac α γ δ)(v:V)(hv:v≠0)(H:admissible v):
 physicalKappa a b θ α γ δ (field θ q) (rot θ v)= -(rot θ v)↔
 q=balance θ ∧ Q v=v:=by
 have e:|field θ q|<1:=abs_lt.mpr (optimal_field hθ q).1
 rw [calibrated_physical_D5 ha hb hθ.1 hθ.2 hj e v hv H,fixed_field_iff hθ q,F1_seed]
theorem quantized_fraction{a b θ α γ δ:ℝ}(ha:0<a)(hb:0<b)
 (hθ:θ∈Ioo (0:ℝ) π)(hj:0<jac α γ δ)(k N:ℕ)(_hN:0<N)(v:V)(hv:v≠0)(H:admissible v):
 physicalKappa a b θ α γ δ (field θ (charge ((k:ℝ)/N))) (rot θ v)= -(rot θ v)↔
 fraction θ=(k:ℝ)/N ∧ Q v=v:=by
 rw [physical_fixed_charge ha hb hθ hj v hv H,balance_fraction]
 have inj:Function.Injective charge:=by
  intro x y E
  unfold charge at E
  exact mul_left_cancel₀ (by positivity:3*π/2≠0) E
 rw [inj.eq_iff]
 tauto
#print axioms fixed_field_iff
#print axioms physical_fixed_charge
#print axioms quantized_fraction
end AdS5CFT4.SUSY.D5Wilson

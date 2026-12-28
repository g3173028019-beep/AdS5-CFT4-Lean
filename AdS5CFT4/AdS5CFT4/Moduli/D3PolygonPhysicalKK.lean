import AdS5CFT4.Moduli.D3PolygonGegenbauer
import AdS5CFT4.Moduli.D3PolygonOrbitDistinction
/-! The actual exterior D3 Green multipoles of the two finite equal
charge source sets agree through degrees k<n for all spherical
polarizations, not only their holomorphic/null trace readout. -/
noncomputable section
open Complex Finset AdS5CFT4.Moduli AdS5CFT4.Moduli.Multipoles
open scoped ComplexConjugate BigOperators
namespace AdS5CFT4.Moduli.Polygon
lemma physical_ring_norm(n:ℕ)(hn:0<n)(α ρ:ℝ)(u:ℂ)(hu:u*conj u=1)(a:Fin n):
 ‖branePosition α (ringPos n ρ u a)‖^2=(stringScale α)^2*ρ^2:=by
 rw [branePosition,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
 have E:‖scalarCoordinates (ringPos n ρ u a)‖^2=massSq (ringPos n ρ u a):=by
  rw [EuclideanSpace.real_norm_sq_eq];rfl
 rw [E,ring_radius_sq n hn ρ u hu a]
lemma physical_gegen_ring(n:ℕ)(hn:0<n)(α ρ:ℝ)(u v:ℂ)(hu:u*conj u=1)(hv:v*conj v=1)
 (q:Polar)(k:ℕ)(hk:k<n):
 (∑a:Fin n,gegen k (dotq q (branePosition α (ringPos n ρ u a)))
        (qsq q*(‖branePosition α (ringPos n ρ u a)‖^2:ℝ)))=
 ∑a:Fin n,gegen k (dotq q (branePosition α (ringPos n ρ v a)))
        (qsq q*(‖branePosition α (ringPos n ρ v a)‖^2:ℝ)):=by
 simp only [brane_dot,physical_ring_norm n hn α ρ u hu,physical_ring_norm n hn α ρ v hv]
 apply all_gegen_from_powers
 intro r hr
 simp only [mul_pow,←Finset.mul_sum]
 rw [lower_polar_sum n hn ρ u v hu hv q r (hr.trans_lt hk)]
def physicalMoment(n:ℕ)(ρ R:ℝ)(u:ℂ)(gs α:ℝ)(q:Polar)(k:ℕ):ℂ:=
 moment (fun a=>branePosition α (bothPos n ρ R u a)) (fun _=>d3Charge gs α 1) q k
theorem actual_full_green_low(n:ℕ)(hn:0<n)(ρ R gs α:ℝ)(q:Polar)(k:ℕ)(hk:k<n):
 physicalMoment n ρ R 1 gs α q k=physicalMoment n ρ R (halfPhase n) gs α q k:=by
 unfold physicalMoment moment
 simp only [bothPos,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,←Finset.mul_sum]
 rw [physical_gegen_ring n hn α R 1 (halfPhase n) (by simp) (half_unit n hn) q k hk]
theorem actual_first_distinct_green(n:ℕ)(hn:0<n)(ρ R gs α:ℝ)
 (hR:0<R)(hs:0<gs)(ha:0<α):
 physicalMoment n ρ R 1 gs α pole n≠physicalMoment n ρ R (halfPhase n) gs α pole n:=by
 unfold physicalMoment
 rw [finite_N_harmonic_trace gs α pole pole_null n _ (bothPos n ρ R 1) (GaugeEquivalent.refl _),
    finite_N_harmonic_trace gs α pole pole_null n _ (bothPos n ρ R (halfPhase n)) (GaugeEquivalent.refl _)]
 intro H
 have pos:0<d3Charge gs α 1*(n+1:ℝ)*(2*stringScale α)^n:=by
  apply mul_pos (mul_pos (d3Charge_positive hs ha (by decide)) (by positivity)) (pow_pos _ _)
  exact mul_pos (by norm_num) (stringScale_pos ha)
 have ne:(d3Charge gs α 1:ℂ)*(n+1:ℂ)*(2*(stringScale α:ℂ))^n≠0:=by exact_mod_cast pos.ne'
 have E:=mul_left_cancel₀ ne H
 obtain ⟨A,B⟩:=top_actual_vev n hn ρ R
 rw [A,B] at E
 have F:(n:ℝ)*ρ^n+(n:ℝ)*R^n=(n:ℝ)*ρ^n-(n:ℝ)*R^n:=by exact_mod_cast E
 have h:0<(n:ℝ)*R^n:=mul_pos (by exact_mod_cast hn) (pow_pos hR n)
 linarith
#print axioms actual_full_green_low
#print axioms actual_first_distinct_green
end AdS5CFT4.Moduli.Polygon

import AdS5CFT4.Moduli.D3FiniteFlux
/-! Actual spherical RR fluxes at arbitrary observer centres
separate the discrete source charge measure, including coincident
stack multiplicities. Unlike the prior exterior harmonic multipoles,
this is a local spherical measurement, not an exterior inverse theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open Real Set Metric MeasureTheory Filter Finset
open scoped Topology BigOperators

theorem isolating_radii {K:ℕ}(P:Fin K→D3Transverse)(p:D3Transverse):
 ∀ᶠ r in 𝓝[>](0:ℝ),
    (∀i,r≠‖P i-p‖) ∧ (∀i,‖P i-p‖<r↔P i=p):=by
 classical
 have E:∀ᶠ r in 𝓝[>](0:ℝ),∀i:Fin K,P i ≠ p → r < ‖P i-p‖:=by
  apply Filter.eventually_all.mpr
  intro i
  by_cases h:P i=p
  · exact .of_forall fun r hn=>(hn h).elim
  · have D:0<‖P i-p‖:=norm_pos_iff.mpr (sub_ne_zero.mpr h)
    filter_upwards [(eventually_lt_nhds D).filter_mono nhdsWithin_le_nhds] with r hr _
    exact hr
 filter_upwards [self_mem_nhdsWithin,E] with r hr he
 have rp:0<r:=hr
 constructor
 · intro i
   by_cases h:P i=p
   · simp [h,rp.ne']
   · exact (he i h).ne
 · intro i
   by_cases h:P i=p
   · simp [h,rp]
   · simp [h,not_lt.mpr (he i h).le]

theorem actual_flux_distinguishes_charge_measure {K J:ℕ}{gs α:ℝ}
 (gsp:0<gs)(ap:0<α)(h h':ℝ)(P:Fin K→D3Transverse)(R:Fin J→D3Transverse)
 (N:Fin K→ℕ)(M:Fin J→ℕ)
 (same:∀p:D3Transverse,∀r>0,(∀i,r≠‖P i-p‖)→(∀j,r≠‖R j-p‖)→
   fluxAround gs h P (fun i=>d3Charge gs α (N i)) p r=
   fluxAround gs h' R (fun j=>d3Charge gs α (M j)) p r):
 ∀p:D3Transverse,(∑i:Fin K,if P i=p then N i else 0)=∑j:Fin J,if R j=p then M j else 0:=by
 classical
 intro p
 have E:∀ᶠ r in 𝓝[>](0:ℝ),0<r ∧
    ((∀i,r≠‖P i-p‖) ∧ (∀i,‖P i-p‖<r↔P i=p)) ∧
    ((∀j,r≠‖R j-p‖) ∧ (∀j,‖R j-p‖<r↔R j=p)):=by
  filter_upwards [self_mem_nhdsWithin,isolating_radii P p,isolating_radii R p] with r hr H L
  exact ⟨hr,H,L⟩
 obtain ⟨r,rp,HP,HR⟩:=E.exists
 have Q:=same p r rp HP.1 HR.1
 rw [actual_integer_enclosure gsp ap h P N p rp HP.1,
    actual_integer_enclosure gsp ap h' R M p rp HR.1] at Q
 simp_rw [HP.2,HR.2] at Q
 have H:=mul_left_cancel₀ (show (2*π)^4*α^2≠0 by positivity) Q
 exact_mod_cast H

#print axioms actual_flux_distinguishes_charge_measure
end AdS5CFT4.Moduli.Multi.Shell

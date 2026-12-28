import AdS5CFT4.Perturbative.BESAllWeakTail
/-! # Full rather than selected weak dressing phase.
Uniform convergence of the omitted actual charge terms proves that
the previously checked leading Konishi physical phase is indeed the
leading coefficient of the complete defined BES series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
theorem actual_tail_scaled_zero (p q:ℝ):
    Tendsto (fun g:ℝ=>(theta g p q-theta23 g p q)/g^6) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
  have H:Tendsto (fun g:ℝ=>4194304*|g|^2*zeta 3) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    have C:Continuous (fun g:ℝ=>4194304*|g|^2*zeta 3):=by fun_prop
    have T:Tendsto (fun g:ℝ=>4194304*|g|^2*zeta 3) (𝓝 (0:ℝ)) (𝓝 (4194304*|(0:ℝ)|^2*zeta 3)):=C.continuousAt.tendsto
    simpa using T.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤𝓝 0)
  apply squeeze_zero_norm' _ H
  have E:∀ᶠ g:ℝ in 𝓝[≠] (0:ℝ),|g|≤1/8:=by
    have T:∀ᶠ g:ℝ in 𝓝 (0:ℝ),g∈Ioo (-(1/8:ℝ)) (1/8):=Ioo_mem_nhds (by norm_num) (by norm_num)
    exact (T.filter_mono nhdsWithin_le_nhds).mono (fun g G=>abs_le.mpr ⟨G.1.le,G.2.le⟩)
  filter_upwards [E,self_mem_nhdsWithin (a:=(0:ℝ)) (s:={0}ᶜ)] with g G N
  have P : 0 < |g| :=abs_pos.mpr (show g≠0 from N)
  rw [Real.norm_eq_abs,abs_div,abs_pow]
  calc _≤(4194304*|g|^8*zeta 3)/|g|^6:=div_le_div_of_nonneg_right (actual_full_leading_tail g p q G) (by positivity)
       _=_:=by field_simp [P.ne'] <;>ring
theorem actual_full_konishi_leading:
    Tendsto (fun g:ℝ=>theta g (2*π/3) (-(2*π/3))/g^6) (𝓝[≠] 0)
      (𝓝 (-36*Real.sqrt 3*zeta 3)):=by
  have E:=konishi_lead.add (actual_tail_scaled_zero (2*π/3) (-(2*π/3)))
  simp only [add_zero] at E
  apply E.congr'
  exact Eventually.of_forall (fun g=>by dsimp only;rw [←add_div];congr 1;ring)
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.actual_full_konishi_leading

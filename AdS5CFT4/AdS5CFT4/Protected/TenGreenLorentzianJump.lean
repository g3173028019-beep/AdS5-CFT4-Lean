import AdS5CFT4.Protected.TenGreenLorentzianKernel
/-! True distribution test of the imaginary Lorentzian boundary value.
Three integrations by parts, each with literal zero endpoint jets,
reduce the fourth order chord singularity to the actual Poisson
approximate identity. No full global Green prescription is asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Lorentzian
open Real Complex Filter MeasureTheory Set Function AdS5CFT4.Protected.ScalarKL
open scoped Topology Interval

/-- A compactly supported C³ test with its genuine derivative jets.
The endpoint conditions hold for any such test by choosing R larger
than its compact support. -/
structure ChordTest where
 R:ℝ
 Rpos:0<R
 f0:ℝ→ℝ
 f1:ℝ→ℝ
 f2:ℝ→ℝ
 f3:ℝ→ℝ
 jet0:∀x,HasDerivAt f0 (f1 x) x
 jet1:∀x,HasDerivAt f1 (f2 x) x
 jet2:∀x,HasDerivAt f2 (f3 x) x
 cont3:Continuous f3
 outside:∀x,x≤ -R∨R≤x → f0 x=0∧f1 x=0∧f2 x=0∧f3 x=0

lemma ChordTest.cont0(F:ChordTest):Continuous F.f0:=continuous_iff_continuousAt.mpr fun x=>(F.jet0 x).continuousAt
lemma ChordTest.cont1(F:ChordTest):Continuous F.f1:=continuous_iff_continuousAt.mpr fun x=>(F.jet1 x).continuousAt
lemma ChordTest.cont2(F:ChordTest):Continuous F.f2:=continuous_iff_continuousAt.mpr fun x=>(F.jet2 x).continuousAt

lemma compact_ibp {R:ℝ}(hR:0<R){f f' k k':ℝ→ℝ}
 (hf:∀x,HasDerivAt f (f' x) x)(hk:∀x,HasDerivAt k (k' x) x)
 (cf:Continuous f')(ck:Continuous k')
 (zeroL:f (-R)=0)(zeroR:f R=0):
 (∫x in -R..R,f x*k' x)= -(∫x in -R..R,f' x*k x):=by
 have F:Continuous f:=continuous_iff_continuousAt.mpr fun x=>(hf x).continuousAt
 have K:Continuous k:=continuous_iff_continuousAt.mpr fun x=>(hk x).continuousAt
 rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt F.continuousOn K.continuousOn
    (fun x _=>hf x) (fun x _=>hk x) (cf.intervalIntegrable _ _) (ck.intervalIntegrable _ _)]
 simp [zeroL,zeroR]

lemma ChordTest.support_f0(F:ChordTest):support F.f0⊆Ioc (-F.R) F.R:=by
 intro x hx
 by_contra H
 rw [mem_support] at hx
 exact hx (F.outside x (by
   by_cases h:x≤ -F.R
   · exact Or.inl h
   · exact Or.inr (le_of_lt (not_le.mp (fun a=>H ⟨lt_of_not_ge h,a⟩))))).1
lemma ChordTest.support_f3(F:ChordTest):support F.f3⊆Ioc (-F.R) F.R:=by
 intro x hx
 by_contra H
 rw [mem_support] at hx
 exact hx (F.outside x (by
   by_cases h:x≤ -F.R
   · exact Or.inl h
   · exact Or.inr (le_of_lt (not_le.mp (fun a=>H ⟨lt_of_not_ge h,a⟩))))).2.2.2

lemma ChordTest.f3compact(F:ChordTest):HasCompactSupport F.f3:=by
 exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (F.support_f3.trans Ioc_subset_Icc_self)

theorem actual_three_ibp(F:ChordTest){e:ℝ}(he:0<e):
 (∫x:ℝ,F.f0 x*(analytic e x).im)= -(1/6)*(∫x:ℝ,F.f3 x*poisson e x):=by
 rw [←intervalIntegral.integral_eq_integral_of_support_subset
      (show support (fun x:ℝ=>F.f0 x*(analytic e x).im)⊆Ioc (-F.R) F.R from
        fun x hx=>F.support_f0 (by
         rw [mem_support] at hx ⊢;intro H;exact hx (by simp [H]))),
    ←intervalIntegral.integral_eq_integral_of_support_subset
      (show support (fun x:ℝ=>F.f3 x*poisson e x)⊆Ioc (-F.R) F.R from
        fun x hx=>F.support_f3 (by
         rw [mem_support] at hx ⊢;intro H;exact hx (by simp [H])))]
 have L:=F.outside (-F.R) (Or.inl le_rfl)
 have R:=F.outside F.R (Or.inr le_rfl)
 simp only [imaginary_is_derivative]
 have E:(∫x in -F.R..F.R,F.f0 x*(p3 e x/6))=
    (1/6)*(∫x in -F.R..F.R,F.f0 x*p3 e x):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr
   intro x _;ring
 rw [E,compact_ibp F.Rpos F.jet0 (p2_jet he) F.cont1 (p3_cont he) L.1 R.1,
    compact_ibp F.Rpos F.jet1 (p1_jet he) F.cont2 (p2_cont he) L.2.1 R.2.1,
    compact_ibp F.Rpos F.jet2 (p0_jet he) F.cont3 (p1_cont he) L.2.2.1 R.2.2.1]
 simp [p0]

/-- Im(q+i0)^(-4) = π δ'''(q)/6 in the original tested
distribution convention, with action −π f'''(0)/6. -/
theorem tested_lightcone_jump(F:ChordTest):
 Tendsto (fun e:ℝ=>∫x:ℝ,F.f0 x*(analytic e x).im) (𝓝[>] 0) (𝓝 (-π/6*F.f3 0)):=by
 obtain ⟨C,hC⟩:=F.cont3.bounded_above_of_compact_support F.f3compact
 have hc:0≤C:=(norm_nonneg _).trans (hC 0)
 have H:=bounded_poisson_limit F.f3 0 C F.cont3.measurable F.cont3.continuousAt hc hC
 simp only [sub_zero] at H
 have E:=H.const_mul (-(1/6):ℝ)
 rw [show -(1/6)*(π*F.f3 0)= -π/6*F.f3 0 by ring] at E
 exact E.congr' (show ∀ᶠ e in 𝓝[>] (0:ℝ),
   -(1/6)*(∫x:ℝ,F.f3 x*poisson e x)=∫x:ℝ,F.f0 x*(analytic e x).im from by
     filter_upwards [self_mem_nhdsWithin] with e he
     exact (actual_three_ibp F he).symm)

lemma tested_off_cone(F:ChordTest)(h:F.f3 0=0):
 Tendsto (fun e:ℝ=>∫x:ℝ,F.f0 x*(analytic e x).im) (𝓝[>] 0) (𝓝 0):=by
 simpa [h] using tested_lightcone_jump F

#print axioms actual_three_ibp
#print axioms tested_lightcone_jump
#print axioms tested_off_cone
end AdS5CFT4.Protected.TenGreen.Lorentzian

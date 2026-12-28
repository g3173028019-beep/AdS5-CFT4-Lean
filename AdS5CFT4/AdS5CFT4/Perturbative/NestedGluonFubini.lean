import AdS5CFT4.Perturbative.NestedGluonKernel

/-! The real thermodynamic auxiliary nesting product is the actual
two-dimensional Fermi-weighted integral, with genuine absolute
Fubini justified for a continuous L1 density. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set BES BES.Cusp AF

abbrev positiveMeasure:Measure ℝ:=volume.restrict (Ioi 0)
def firstF(t:ℝ):ℝ:=t*fermi t

theorem firstF_L1:Integrable firstF positiveMeasure:=by
  unfold firstF
  change IntegrableOn (fun t:ℝ=>t*fermi t) (Ioi 0)
  simpa only [pow_one] using fermi_weight_L1 1

theorem firstF_cont : Continuous firstF:=by
  have FC:Continuous fermi:=by rw [show fermi=Octagon.logistic from funext fermi_to_logistic];exact Octagon.logistic_cont
  exact continuous_id.mul FC

theorem nested_product_L1(g t:ℝ){ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0)):
    Integrable (fun p:ℝ×ℝ=>firstF p.2*(K1 g t p.2*K0 g p.2 p.1*ρ p.1))
      (positiveMeasure.prod positiveMeasure):=by
  have C1:Continuous (fun p:ℝ×ℝ=>K1 g t p.2):=by
    change Continuous ((K1 g t) ∘ (Prod.snd:ℝ×ℝ→ℝ))
    exact (K1_right_cont g t).comp continuous_snd
  have C0:Continuous (fun p:ℝ×ℝ=>K0 g p.2 p.1):=by
    change Continuous ((fun q:ℝ×ℝ=>K0 g q.1 q.2) ∘ (fun p:ℝ×ℝ=>(p.2,p.1)))
    exact (continuous_K0 g).comp (continuous_snd.prodMk continuous_fst)
  have Q:=C1.mul C0
  have R1:Continuous (fun p:ℝ×ℝ=>ρ p.1):=C.comp continuous_fst
  have R2:Continuous (fun p:ℝ×ℝ=>firstF p.2):=firstF_cont.comp continuous_snd
  have T:Continuous (fun p:ℝ×ℝ=>firstF p.2*(K1 g t p.2*K0 g p.2 p.1*ρ p.1)):=R2.mul (Q.mul R1)
  apply (((R.norm.mul_prod firstF_L1.norm).const_mul (1/4))).mono' T.aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖firstF p.2*(K1 g t p.2*K0 g p.2 p.1*ρ p.1)‖≤(1/4)*(‖ρ p.1‖*‖firstF p.2‖)
  rw [norm_mul,norm_mul,norm_mul,Real.norm_eq_abs (K1 g t p.2),Real.norm_eq_abs (K0 g p.2 p.1)]
  have B:|K1 g t p.2| * |K0 g p.2 p.1|≤1/4:=
    (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  calc _≤‖firstF p.2‖*((1/4)*‖ρ p.1‖):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right B (norm_nonneg _)) (norm_nonneg _)
       _=_:=by ring

theorem actual_nesting_Fubini(g t:ℝ){ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0)):
    Kact (Kn g) ρ t=
      4*g^2*(∫r in Ioi (0:ℝ),firstF r*K1 g t r*Kact (K0 g) ρ r):=by
  unfold Kact Kn
  have E:∀ s:ℝ,4*g^2*(∫r in Ioi (0:ℝ),r*fermi r*(K1 g t r*K0 g r s))*ρ s=
    4*g^2*(∫r in Ioi (0:ℝ),firstF r*(K1 g t r*K0 g r s*ρ s)):=by
    intro s
    unfold firstF
    rw [mul_assoc,←integral_mul_const]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun r=>by ring)
  simp_rw [E]
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap (f:=fun s r=>firstF r*(K1 g t r*K0 g r s*ρ s)) (nested_product_L1 g t C R)]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  change (∫s in Ioi (0:ℝ),firstF r*(K1 g t r*K0 g r s*ρ s))=
    firstF r*K1 g t r*(∫s in Ioi (0:ℝ),K0 g r s*ρ s)
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  ring

#print axioms nested_product_L1
#print axioms actual_nesting_Fubini
end AdS5CFT4.Perturbative.NestedGluon

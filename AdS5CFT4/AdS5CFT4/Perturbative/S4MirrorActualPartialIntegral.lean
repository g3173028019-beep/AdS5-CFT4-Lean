import AdS5CFT4.Perturbative.S4MirrorPolePolynomial
import AdS5CFT4.Perturbative.S4MirrorRealIntegral
import AdS5CFT4.Perturbative.MirrorPoleNoInfinityResidue
/-! Actual S=4 Q≥2 virtual-multiplet integral equals the upper-plane
simple Laurent coefficients of its true polynomial partial fraction
expansion, using the common-cutoff real integrals and algebraic
vanishing of the residue sum. No full complex residue theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Polynomial MeasureTheory Finset
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false

def PhysicalExpansion(Q:ℝ)(c:(p:ℂ)→Fin (poleOrder Q p)→ℂ):Prop:=
    physicalNumerator Q=∑p∈poleSites Q,∑j:Fin (poleOrder Q p),C (c p j)*lin p^j.val*
      poleDen ((poleSites Q).erase p) (poleOrder Q)

theorem physicalExpansion_exists {Q:ℝ}(H:1<Q):
    ∃c,PhysicalExpansion Q c:=proper_linear_expansion _ _ _ (actual_proper_degree H)

theorem numerator_strong_proper {Q:ℝ}(H:1<Q):
    (physicalNumerator Q).natDegree≤8:=by
  unfold physicalNumerator
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply natDegree_pow_le.trans
  linarith [numPolyDegree (Q:ℂ)]

theorem actual_partial_integrable {Q:ℕ}(H:1<Q):
    Integrable (fun x:ℝ=>(physicalNumerator (Q:ℝ)).eval (x:ℂ)/
      (poleDen (poleSites (Q:ℝ)) (poleOrder (Q:ℝ))).eval (x:ℂ)):=by
  have H0:1<(Q:ℝ):=by exact_mod_cast H
  have E:Q≠1:=by omega
  have L:=filled_integrable (show 0<Q by omega)
  have C:filled Q=fun x:ℝ=>rationalKernel Q x:=by
    funext x
    simp [filled,E]
  rw [C] at L
  apply L.congr
  exact ae_of_all _ fun x=>by
    simpa only [Complex.ofReal_natCast] using literal_kernel_ratio H0 (x:ℂ)

theorem actual_partial_period {Q:ℕ}(H:1<Q)(c:(p:ℂ)→Fin (poleOrder (Q:ℝ) p)→ℂ)
    (F:PhysicalExpansion (Q:ℝ) c):
    (∫q:ℝ,rawKernel Q q)=2*(Real.pi:ℂ)*I*
      ∑p∈(poleSites (Q:ℝ)).filter (fun p=>0<p.im),firstCoefficient (poleOrder (Q:ℝ)) c p:=by
  have H0:1<(Q:ℝ):=by exact_mod_cast H
  have E:Q≠1:=by omega
  have A:=partial_period _ _ _ c F (physical_site_nonreal H0) (actual_partial_integrable H)
  have D:(physicalNumerator (Q:ℝ)).natDegree<
      (poleDen (poleSites (Q:ℝ)) (poleOrder (Q:ℝ))).natDegree-1:=by
    rw [poleDen_physical_degree H0];have :=numerator_strong_proper H0;omega
  have N:=all_first_coeff_zero _ _ _ c F D
  rw [signed_period_upper _ _ _ N] at A
  have C:filled Q=fun x:ℝ=>rationalKernel Q x:=by
    funext x
    simp [filled,E]
  rw [actual_integral (by omega),C]
  calc
    _=∫x:ℝ,(physicalNumerator (Q:ℝ)).eval (x:ℂ)/
      (poleDen (poleSites (Q:ℝ)) (poleOrder (Q:ℝ))).eval (x:ℂ):=by
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by simpa only [Complex.ofReal_natCast] using literal_kernel_ratio H0 (x:ℂ)
    _=_:=A
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_partial_period

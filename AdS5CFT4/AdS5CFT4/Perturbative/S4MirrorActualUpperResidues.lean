import AdS5CFT4.Perturbative.S4MirrorActualCentralCoeff
import AdS5CFT4.Perturbative.S4MirrorDynLocalResidues
/-! Identify each actual upper simple Laurent coefficient with the
previously proved punctured limits of the four plus and four minus
physical Baxter poles. Then sum the literal upper-site filter by
the proved injective pole labeling, not a fitted residue list; the shared local factor continuity is also reused at Q=1. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter Set Polynomial Finset
open scoped Topology
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false
theorem actual_plus_site(Q:ℝ)(i:Fin 4):shiftedSite Q 0 i=polePlus Q (root4 i):=by
  unfold shiftedSite
  rw [show poleRoot i=root4 i by fin_cases i <;>simp [poleRoot,root4],show shiftLayer Q 0=Q+1 by rfl]
  unfold polePlus;push_cast;ring
theorem actual_minus_site(Q:ℝ)(i:Fin 4):shiftedSite Q 2 i=poleMinus Q (root4 i):=by
  unfold shiftedSite
  rw [show poleRoot i=root4 i by fin_cases i <;>simp [poleRoot,root4],show shiftLayer Q 2=Q-1 by rfl]
  unfold poleMinus;push_cast;ring
theorem shifted_site_mem(Q:ℝ)(j i:Fin 4):shiftedSite Q j i∈poleSites Q:=
  mem_image.mpr ⟨Sum.inr (j,i),mem_univ _,rfl⟩

theorem plus_partial_coefficient {Q:ℝ}(H:1<Q)
    (c:(p:ℂ)→Fin (poleOrder Q p)→ℂ)(F:PhysicalExpansion Q c)(i:Fin 4):
    firstCoefficient (poleOrder Q) c (shiftedSite Q 0 i)=plusRes Q (root4 i):=by
  have A:=actual_simple_readout (poleSites Q) (poleOrder Q) (physicalNumerator Q) c F
    (shifted_site_mem Q 0 i) (site_order_shift H 0 i)
  simp_rw [←literal_kernel_ratio H,actual_plus_site] at A
  rw [actual_plus_site]
  exact tendsto_nhds_unique A (actual_plus_residue Q (by linarith) (by linarith) i)
theorem minus_partial_coefficient {Q:ℝ}(H:1<Q)
    (c:(p:ℂ)→Fin (poleOrder Q p)→ℂ)(F:PhysicalExpansion Q c)(i:Fin 4):
    firstCoefficient (poleOrder Q) c (shiftedSite Q 2 i)=minusRes Q i:=by
  have A:=actual_simple_readout (poleSites Q) (poleOrder Q) (physicalNumerator Q) c F
    (shifted_site_mem Q 2 i) (site_order_shift H 2 i)
  simp_rw [←literal_kernel_ratio H,actual_minus_site] at A
  rw [actual_minus_site]
  exact tendsto_nhds_unique A (actual_minus_residue Q H i)

theorem upper_coeff_labels {Q:ℝ}(H:1<Q)(c:(p:ℂ)→Fin (poleOrder Q p)→ℂ)
    (F:PhysicalExpansion Q c):
    (∑p∈(poleSites Q).filter (fun p=>0<p.im),firstCoefficient (poleOrder Q) c p)=
      Complex.I*a3 (Q:ℂ)+(∑i:Fin 4,plusRes Q (root4 i))+(∑i:Fin 4,minusRes Q i):=by
  rw [sum_filter,poleSites,sum_image (fun a _ b _ E=>poleSite_inj H E),Fintype.sum_sum_type]
  simp only [poleSite,Sum.elim_inl,Sum.elim_inr]
  rw [Fin.sum_univ_two,Fintype.sum_prod_type]
  simp only [site_center_im,site_shift_im]
  have Q0:0<Q:=by linarith
  simp only [show (0:Fin 2)=0 from rfl,if_true,Q0,show (1:Fin 2)≠0 by decide,if_false,
    show ¬0< -Q by linarith,add_zero]
  have C0:centerSite Q 0=Complex.I*(Q:ℂ):=by simp [centerSite]
  rw [C0,central_partial_coefficient H c F]
  rw [Fin.sum_univ_four]
  have H0:shiftLayer Q 0=Q+1:=rfl
  have H1:shiftLayer Q 1= -(Q+1):=rfl
  have H2:shiftLayer Q 2=Q-1:=rfl
  have H3:shiftLayer Q 3= -(Q-1):=rfl
  rw [H0,H1,H2,H3]
  simp only [show 0<Q+1 by linarith,show ¬0< -(Q+1) by linarith,
     show 0<Q-1 by linarith,show ¬0< -(Q-1) by linarith,if_true,if_false,sum_const_zero,add_zero]
  simp_rw [plus_partial_coefficient H c F,minus_partial_coefficient H c F]
  ring
theorem actual_upper_period {Q:ℕ}(H:1<Q):
    (∫q:ℝ,rawKernel Q q)=2*(Real.pi:ℂ)*Complex.I*
      (Complex.I*a3 (Q:ℂ)+(∑i:Fin 4,plusRes (Q:ℂ) (root4 i))+(∑i:Fin 4,minusRes (Q:ℝ) i)):=by
  have H0:1<(Q:ℝ):=by exact_mod_cast H
  obtain ⟨c,F⟩:=physicalExpansion_exists H0
  rw [actual_partial_period H c F,upper_coeff_labels H0 c F]
  push_cast <;> rfl
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_upper_period

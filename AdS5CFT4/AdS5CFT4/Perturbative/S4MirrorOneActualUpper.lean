import AdS5CFT4.Perturbative.S4MirrorOneCentralCoeff
import AdS5CFT4.Perturbative.S4MirrorActualUpperResidues
import AdS5CFT4.Perturbative.S4MirrorDynOneRegular
/-! The Q=1 exception now closes independently of its historical
long explicit antiderivative: only four shifted sites (height +2)
and the upper central fourth-order site survive. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Polynomial Filter Finset MeasureTheory
open scoped Topology
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false

theorem one_plus_mem(i:Fin 4):shiftedSite 1 0 i∈oneSites:=by
  apply mem_image.mpr
  exact ⟨Sum.inr (0,i),mem_univ _,rfl⟩
theorem one_plus_order(i:Fin 4):oneOrders (shiftedSite 1 0 i)=1:=one_shift_order 0 i
theorem one_plus_coefficient (c:(p:ℂ)→Fin (oneOrders p)→ℂ)(F:OneExpansion c)(i:Fin 4):
    firstCoefficient oneOrders c (shiftedSite 1 0 i)=plusRes 1 (root4 i):=by
  have A:=actual_simple_readout oneSites oneOrders oneNum c F (one_plus_mem i) (one_plus_order i)
  simp_rw [←one_ratio,actual_plus_site] at A
  have E:=actual_plus_residue 1 (by norm_num) (by norm_num) i
  have B:=E.congr' (by
    filter_upwards [one_eventual_rational i] with z Z
    change (z-polePlus 1 (root4 i))*rationalKernel 1 z=(z-polePlus 1 (root4 i))*oneKernel z
    rw [Z])
  norm_num at A B
  rw [actual_plus_site]
  exact tendsto_nhds_unique A B
theorem one_upper_coefficients (c:(p:ℂ)→Fin (oneOrders p)→ℂ)(F:OneExpansion c):
    (∑p∈oneSites.filter (fun p=>0<p.im),firstCoefficient oneOrders c p)=
      Complex.I*a3 1+∑i:Fin 4,plusRes 1 (root4 i):=by
  rw [sum_filter,oneSites,sum_image (fun a _ b _ E=>oneSite_inj E),Fintype.sum_sum_type]
  simp only [oneSite,Sum.elim_inl,Sum.elim_inr]
  rw [Fin.sum_univ_two,Fintype.sum_prod_type]
  simp only [site_center_im,site_shift_im,one_shiftLayer]
  norm_num
  have C0:centerSite 1 0=Complex.I:=by simp [centerSite]
  rw [C0,one_central_coefficient c F]
  norm_num
  simp_rw [one_plus_coefficient c F]
theorem actual_one_upper_period:
    (∫q:ℝ,rawKernel 1 q)=2*(Real.pi:ℂ)*Complex.I*(Complex.I*a3 1+∑i:Fin 4,plusRes 1 (root4 i)):=by
  obtain ⟨c,F⟩:=one_expansion_exists
  rw [one_actual_period c F,one_upper_coefficients c F]
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_one_upper_period

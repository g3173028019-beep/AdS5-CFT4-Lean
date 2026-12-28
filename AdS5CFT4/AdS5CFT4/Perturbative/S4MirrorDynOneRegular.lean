import AdS5CFT4.Perturbative.S4MirrorDynLocalResidues
/-! This is the original verified Q=1 punctured rational-to-filled
bridge, extracted into its actual narrow dependency leaf. The
historical Q=1 primitive/atom equality remains in the downstream
OneBoundary module. No theorem body is changed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter Finset
open scoped Topology
set_option backward.isDefEq.respectTransparency true
theorem one_eventual_rational(i:Fin 4):
    (fun z:ℂ=>rationalKernel 1 z)=ᶠ[𝓝[≠] (polePlus 1 (root4 i))] oneKernel:=by
  let u:=root4 i
  have U:P u=0:=physical_roots i
  obtain ⟨A,B,C,E⟩:=root_factor_nonzero 1 (by norm_num) (by norm_num) i
  have F:=root_derivative_ne i
  have K:plusRegDen 1 u (polePlus 1 u)≠0:=by
    rw [plusRegDen_at]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 A) B) C) E) F
  have T:Continuous (plusRegDen 1 u):=plusRegDen_cont 1 u
  filter_upwards [(T.continuousAt.eventually_ne K).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z V Z
  change z≠polePlus 1 u at Z
  have J:D 1 z^4*R 1 z≠0:=by
    rw [original_den_factor 1 u z U]
    exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr Z) (by norm_num)) V
  have D0:D 1 z≠0:=by intro H;simp [H] at J
  have R0:R 1 z≠0:=by intro H;simp [H] at J
  rw [R_one] at R0
  have P0:P (z/2)≠0:=by intro H;simp [H] at R0
  have N:P (z/2+I)≠0:=by intro H;simp [H] at R0
  have M:P (z/2-I)≠0:=by intro H;simp [H] at R0
  exact one_cancel D0 P0 N M
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_eventual_rational

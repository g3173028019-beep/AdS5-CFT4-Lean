import AdS5CFT4.Localization.RectangleMidpointResidueTotal
import AdS5CFT4.Localization.RectangleMidpointResidueJet
/-! The independent real collision-safe representation is the entire
original conditional complex mixed-rectangle color sum, not just its
real part. Both simple residue and moving-width derivative are real
only after the complete color sum. -/
noncomputable section
open Complex Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.RectangleMidpoint
def complexUpperSum{N:ℕ}(A B:ℝ)(a:Fin N→ℝ):ℂ:=
  ∑i:Fin N,Cupper (A:ℂ) B a i

theorem upper_residue_actual{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a)(i:Fin N):
    Cupper (A:ℂ) B a i=I*residue A B a (Sum.inl i):=by
  unfold Cupper Cedge
  rw [residue_upper A0 B a H]
  unfold upperProduct termEdge
  have Az:(A:ℂ)≠0:=by exact_mod_cast A0.ne'
  field_simp [I_ne_zero,Az]

theorem complexUpper_real{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a):
    (complexUpperSum A B a).im=0:=by
  have J:=congrArg Complex.re (residue_total_zero A0 B a H)
  rw [Fintype.sum_sum_type,←sum_add_distrib,Complex.re_sum] at J
  simp only [Complex.add_re,residue_lower_conj A0 B a H,Complex.star_def,Complex.conj_re,←two_mul,←mul_sum,Complex.zero_re] at J
  unfold complexUpperSum
  simp_rw [upper_residue_actual A0 B a H,Complex.im_sum,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
  linarith

theorem complexJet_real{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a):
    (∑i:Fin N,upperJet A B a i).im=0:=by
  have D:HasDerivAt (fun t:ℝ↦complexUpperSum t B a) (∑i:Fin N,upperJet A B a i) A:=
    HasDerivAt.fun_sum (u:=univ) fun i _↦(upper_deriv A0 B a H i).comp_ofReal
  have J:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt A D
  have E:(fun t:ℝ↦(complexUpperSum t B a).im)=ᶠ[𝓝 A] (fun _↦(0:ℝ)):=by
    filter_upwards [eventually_gt_nhds A0] with t T
    exact complexUpper_real T B a H
  have K:HasDerivAt (fun _ :ℝ↦(0:ℝ)) (∑i:Fin N,upperJet A B a i).im A:=
    J.congr_of_eventuallyEq E.symm
  exact K.unique (hasDerivAt_const A (0:ℝ))

#print axioms complexJet_real
end AdS5CFT4.Localization.RectangleMidpoint

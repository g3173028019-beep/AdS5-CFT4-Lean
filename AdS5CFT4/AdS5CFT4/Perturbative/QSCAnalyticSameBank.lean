import AdS5CFT4.Perturbative.QSCAnalyticCutNonzero
import AdS5CFT4.Perturbative.QSCCutReflection
import Mathlib.Analysis.Normed.Module.Connected

/-! Exact upper-arc gluing of the two selected columns,
if it holds everywhere on that arc, continues to the
entire unit Zhukovsky circle under the actual common
analytic Laurent radius >1. Thus the two author
notebook banks are not independent at an EXACT
continuum zero, though both are important in finite
collocation. This does not establish a zero or other
full QSC gluing rows. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def unitRootCircle:Set ℂ:=sphere 0 1

theorem unitRootCircle_connected:IsPreconnected unitRootCircle:=
  isPreconnected_sphere (by simp) (0:ℂ) 1

theorem unitCircle_I:I∈unitRootCircle:=by simp [unitRootCircle,mem_sphere_iff_norm]

theorem unitCircle_norm(x:ℂ)(X:x∈unitRootCircle):‖x‖=1:=by simpa [unitRootCircle,mem_sphere_iff_norm] using X

theorem unitCircle_ne(x:ℂ)(X:x∈unitRootCircle):x≠0:=norm_ne_zero_iff.mp (by rw [unitCircle_norm x X];norm_num)

theorem unitCircle_reflect(x:ℂ)(X:x∈unitRootCircle):-x⁻¹∈unitRootCircle:=by
  simp [unitRootCircle,mem_sphere_iff_norm,norm_inv,unitCircle_norm x X]

theorem unitCircle_domain(g R:ℝ)(G:0<g)(R1:1<R):unitRootCircle⊆analyticRootDomain g R:=by
  intro x X
  have N:=unitCircle_norm x X
  have A:rapidity g x∈cut g:=unit_maps_cut g G N
  refine ⟨⟨unitCircle_ne x X,?_⟩,?_⟩
  · simp [Complex.add_im,A.1]
  · change ‖x⁻¹^2‖<R
    rw [norm_pow,norm_inv,N,inv_one,one_pow]
    exact R1

theorem unitCircle_bank(g t:ℝ)(G:0<g)(T:|t|<2*g)(b:Bool):bankRoot g b t∈unitRootCircle:=by
  cases b <;>simp [unitRootCircle,mem_sphere_iff_norm,bankRoot,norm_inv,upperRoot_norm g t G T]

theorem analytic_raw_rootQ_bank(g:ℝ)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)(G:0<g)
    (t:ℝ)(T:|t|<2*g)(b:Bool):
    analyticRootQRaw g f q (bankRoot g b t)=analyticCutQRaw g f q b t:=by
  cases b
  · exact analytic_raw_rootQ_upperBank g f q G t T
  · unfold analyticRootQRaw analyticCutQRaw analyticBankP bankRoot
    simp only [Bool.true_eq,ite_true]
    have J:rapidity g (upperRoot g t)⁻¹=rapidity g (upperRoot g t):=by unfold rapidity;rw [inv_inv,add_comm]
    rw [J,upperRoot_map g t G T]

theorem exact_upper_bank_continuation(g R:ℝ)(G:0<g)(R1:1<R)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(D:∀u,0<u.im→MatrixDiffAt q u)(a:ℂ)
    (H:∀t:ℝ,|t|<2*g→analyticCutQRaw g f q false t 0=a*analyticCutQRaw g f q false (-t) 2):
    ∀x∈unitRootCircle,analyticRootQRaw g f q x 0=a*analyticRootQRaw g f q (-x⁻¹) 2:=by
  let L:ℂ→ℂ:=fun x=>analyticRootQRaw g f q x 0
  let K:ℂ→ℂ:=fun x=>a*analyticRootQRaw g f q (-x⁻¹) 2
  have A:AnalyticOnNhd ℂ L unitRootCircle:=fun x X=>
    analytic_raw_rootQ_analytic g R f q F D x (unitCircle_domain g R G R1 X) 0
  have B:AnalyticOnNhd ℂ K unitRootCircle:=by
    intro x X
    let v:ℂ→ℂ:=fun y=> -y⁻¹
    let M:ℂ→ℂ:=fun y=>analyticRootQRaw g f q y 2
    have Q:AnalyticAt ℂ v x:=(analyticAt_id.inv (unitCircle_ne x X)).neg
    have C0:AnalyticAt ℂ M (v x):=analytic_raw_rootQ_analytic g R f q F D (-x⁻¹)
      (unitCircle_domain g R G R1 (unitCircle_reflect x X)) 2
    have C1:AnalyticAt ℂ (M ∘ v) x:=C0.comp Q
    have C2:AnalyticAt ℂ (fun y=>a*(M ∘ v) y) x:=analyticAt_const.mul C1
    exact C2
  have J(t:ℝ)(T:|t|<2*g):L (upperRoot g t)=K (upperRoot g t):=by
    unfold L K
    rw [←root_reflection g t G T,analytic_raw_rootQ_upperBank g f q G t T,
      analytic_raw_rootQ_upperBank g f q G (-t) (by simpa using T)]
    exact H t T
  have X:∃ᶠ x in 𝓝[≠] I,L x=K x:=
    (root_arc_frequent g G (fun x=>L x-K x) (fun t T=>sub_eq_zero.mpr (J t T))).mono (fun _ Z=>sub_eq_zero.mp Z)
  exact A.eqOn_of_preconnected_of_frequently_eq B unitRootCircle_connected unitCircle_I X

theorem exact_upper_implies_lower(g R:ℝ)(G:0<g)(R1:1<R)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(D:∀u,0<u.im→MatrixDiffAt q u)(a:ℂ)
    (H:∀t:ℝ,|t|<2*g→analyticCutQRaw g f q false t 0=a*analyticCutQRaw g f q false (-t) 2):
    ∀t:ℝ,|t|<2*g→analyticCutQRaw g f q true t 0=a*analyticCutQRaw g f q true (-t) 2:=by
  intro t T
  have J:=exact_upper_bank_continuation g R G R1 f q F D a H (bankRoot g true t) (unitCircle_bank g t G T true)
  rw [←bank_root_reflection g t G T true,analytic_raw_rootQ_bank g f q G t T true,
    analytic_raw_rootQ_bank g f q G (-t) (by simpa using T) true] at J
  exact J

#print axioms exact_upper_bank_continuation
#print axioms exact_upper_implies_lower
end AdS5CFT4.Perturbative.QSC.MixedQ

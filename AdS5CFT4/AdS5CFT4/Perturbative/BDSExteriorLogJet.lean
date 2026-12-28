import AdS5CFT4.Perturbative.BDSBareSourceDensity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual derivative of the continuous exterior-root branch,
using the literal uniformization difference quotient. This does
not infer differentiability merely from a formal algebraic root.
The physical branch continuity and exterior existence were
independently established in HexagonPhysicalZhukovsky.xp_cont/spec;
we take precisely those properties as hypotheses, avoiding its
unrelated broad cold closure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real Complex Filter
open scoped Topology ComplexConjugate

theorem exterior_pair_ne {x y:ℂ}(X:1<‖x‖)(Y:1<‖y‖):
    1-x⁻¹*y⁻¹≠0:=by
  have A:‖x⁻¹‖<1:=by rw [norm_inv];exact (inv_lt_one₀ (by linarith)).mpr X
  have B:‖y⁻¹‖<1:=by rw [norm_inv];exact (inv_lt_one₀ (by linarith)).mpr Y
  have C:‖x⁻¹*y⁻¹‖<1:=by
    rw [norm_mul]
    exact (mul_lt_mul_of_pos_right A (norm_pos_iff.mpr (inv_ne_zero (norm_pos_iff.mp (by linarith))))).trans (by simpa using B)
  intro E
  rw [←sub_eq_zero.mp E,norm_one] at C
  exact lt_irrefl _ C

theorem uniform_difference {g:ℝ}{x y:ℂ}(X:x≠0)(Y:y≠0):
    (g:ℂ)*(x+x⁻¹)-(g:ℂ)*(y+y⁻¹)=(g:ℂ)*(x-y)*(1-x⁻¹*y⁻¹):=by
  field_simp [X,Y];ring

theorem exterior_branch_derivative {g:ℝ}(G:g≠0)(x:ℝ→ℂ)(C:Continuous x)
    (X:∀u,1<‖x u‖)(E:∀u,(g:ℂ)*(x u+(x u)⁻¹)=(u:ℂ)+I/2)(u:ℝ):
    HasDerivAt x ((g*(1-(x u)⁻¹*(x u)⁻¹))⁻¹) u:=by
  have N(v:ℝ):x v≠0:=norm_pos_iff.mp (by linarith [X v])
  have D(v:ℝ):1-(x v)⁻¹*(x u)⁻¹≠0:=exterior_pair_ne (X v) (X u)
  have A:Continuous (fun v=>(x v)⁻¹):=C.inv₀ N
  have B:Continuous (fun v=>(g:ℂ)*(1-(x v)⁻¹*(x u)⁻¹)):=
    continuous_const.mul (continuous_const.sub (A.mul continuous_const))
  have F:Continuous (fun v=>((g:ℂ)*(1-(x v)⁻¹*(x u)⁻¹))⁻¹):=
    B.inv₀ (fun v=>mul_ne_zero (Complex.ofReal_ne_zero.mpr G) (D v))
  have T:Tendsto (fun v=>((g:ℂ)*(1-(x v)⁻¹*(x u)⁻¹))⁻¹) (𝓝[≠] u) (𝓝 (((g:ℂ)*(1-(x u)⁻¹*(x u)⁻¹))⁻¹)):=
    F.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with v V
  have V0:v-u≠0:=sub_ne_zero.mpr V
  have W:=uniform_difference (g:=g) (N v) (N u)
  rw [E v,E u,show (v:ℂ)+I/2-((u:ℂ)+I/2)=((v-u:ℝ):ℂ) by push_cast;ring] at W
  rw [slope_def_module,Complex.real_smul,Complex.ofReal_inv]
  have H:((v-u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr V0
  let d:ℂ:=(g:ℂ)*(1-(x v)⁻¹*(x u)⁻¹)
  have DN:d≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr G) (D v)
  have K:((v-u:ℝ):ℂ)=(x v-x u)*d:=by unfold d;linear_combination W
  have J:d⁻¹=((v-u:ℝ):ℂ)⁻¹*(x v-x u):=by
    apply mul_right_cancel₀ DN
    rw [inv_mul_cancel₀ DN,mul_assoc,←K,inv_mul_cancel₀ H]
  exact J

theorem exterior_log_readout {g:ℝ}(G:g≠0)(x:ℝ→ℂ)(C:Continuous x)
    (X:∀u,1<‖x u‖)(E:∀u,(g:ℂ)*(x u+(x u)⁻¹)=(u:ℂ)+I/2)(u:ℝ):
    deriv x u/x u=((g:ℂ)*(x u-(x u)⁻¹))⁻¹:=by
  rw [(exterior_branch_derivative G x C X E u).deriv]
  have N:x u≠0:=norm_pos_iff.mp (by linarith [X u])
  have D:1-(x u)⁻¹*(x u)⁻¹≠0:=exterior_pair_ne (X u) (X u)
  have F:x u-(x u)⁻¹≠0:=exterior_difference_ne (X u)
  field_simp [N,Complex.ofReal_ne_zero.mpr G,D,F]

theorem source_from_actual_log_deriv {g:ℝ}(G:g≠0)(x:ℝ→ℂ)(C:Continuous x)
    (X:∀u,1<‖x u‖)(E:∀u,(g:ℂ)*(x u+(x u)⁻¹)=(u:ℂ)+I/2)(u:ℝ):
    bareSource g u= -(deriv x u/x u).im/π:=by
  rw [exterior_log_readout G x C X E u]
  exact source_density_exact G (X u) (E u).symm

#print axioms exterior_branch_derivative
#print axioms source_from_actual_log_deriv
end AdS5CFT4.Perturbative.BDSBare

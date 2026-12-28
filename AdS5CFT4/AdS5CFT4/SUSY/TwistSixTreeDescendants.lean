import AdS5CFT4.SUSY.TwistSixTreePositionRows
import AdS5CFT4.SUSY.TwistFourQuantumDescendant

/-! # Remove actual twist-four ancestors from the s=6 tree residue
First prove a general determinant jet with the actual low Dolan–Osborn
seed. Then use the independent mixed-charge tree row to show that the
ancestors consume exactly half of the 2222 s=6 logarithm. Thus the
diagonal twist-six *tree* entry is independently verified, not read
back from the already diagonalized data. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedTree
open MixedDesc MixedRow MixedCut OneLoopLC TwistFour Hahn PositiveBlock

def detOf (g:ℝ→ℝ)(x y:ℝ):=(x*g x*f y-y*g y*f x)/(x-y)
def jetOf (g g₀ g' z:ℝ):= -(1-z)/z*g'+(1/z^2+3/(2*z))*g-g₀*f z/z^2

theorem actual_jet {z a b:ℝ}{g:ℝ→ℝ}(p:0<z)(h:z<1)
    (H:HasDerivAt g a z)(E:Tendsto g (𝓝[>] 0) (𝓝 b)):
    Tendsto (fun y↦(detOf g (X (1-z) y) y-g z)/(y*X (1-z) y))
      (𝓝[>] 0) (𝓝 (jetOf (g z) b a z)):=by
  let x:=X (1-z)
  let u:=fun y↦x y*g (x y)*f y/(x y-y)
  have I:x 0=z:=by simp [x,X]
  have K:u 0=g z:=by simp [u,I,f₀,p.ne']
  have d:HasDerivAt x (-(1-z)) 0:=xjet _
  have G:HasDerivAt (fun y↦g (x y)) (a*(-(1-z))) 0:=by
    have S:HasDerivAt g a (x 0):=I ▸ H
    exact S.comp 0 d
  have U:HasDerivAt u (-(1-z)*a+(3/2+1/z)*g z) 0:=by
    apply ((((d.mul G).mul fd₀).div (d.sub (hasDerivAt_id 0)) (by change x 0-0≠0;rw [I,sub_zero];exact p.ne'))).congr_deriv
    simp only [Pi.mul_apply,Pi.sub_apply,I,f₀,id_eq,sub_zero,mul_one];field_simp [p.ne'];ring
  have T:Tendsto x (𝓝[>] 0) (𝓝 z):=by rw [←I];exact d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun y:ℝ↦y) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have D:Tendsto (fun y↦x y-y) (𝓝[>] 0) (𝓝 z):=by simpa using T.sub B
  have F:=(fcont p.le h).tendsto.comp T
  have L:=(U.tendsto_slope_zero_right.div T p.ne').sub ((E.mul F).div (T.mul D) (mul_ne_zero p.ne' p.ne'))
  have R:((-(1-z)*a+(3/2+1/z)*g z)/z-b*f z/(z*z))=jetOf (g z) b a z:=by unfold jetOf;field_simp [p.ne'];ring
  rw [←R];apply L.congr'
  filter_upwards [range' (sub_pos.mpr h) (by linarith:1-z<1),self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with y hh q
  change 0<y at q
  change 0<x y ∧ x y<1 ∧ y<x y at hh
  simp only [Pi.div_apply,zero_add,smul_eq_mul,Function.comp_def]
  rw [K];change y⁻¹*(u y-g z)/x y-g y*f (x y)/(x y*(x y-y))=(detOf g (x y) y-g z)/(y*x y)
  unfold detOf u;field_simp [q.ne',hh.1.ne',(sub_pos.mpr hh.2.2).ne'];ring

theorem tree_edge:Tendsto tc (𝓝[>] 0) (𝓝 (-1/5)):=by
  let a:=fun n↦ -carry 0 n/5
  have J:Summable (fun n↦‖(1/2:ℝ)^n*a n‖):=(tree_series (z:=1/2) (by norm_num) (by norm_num)).summable.norm
  have D:Tendsto (fun z:ℝ↦∑'n:ℕ,z^n*a n) (𝓝[>] 0) (𝓝 (∑'n:ℕ,(0:ℝ)^n*a n)):=by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun n:ℕ↦‖(1/2:ℝ)^n*a n‖) J
    · intro n;exact ((continuous_id.pow n).mul continuous_const).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))] with z Z P n
      change 0<z at Z
      rw [norm_mul,norm_mul];simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg Z.le n),abs_of_nonneg (by positivity:(0:ℝ)≤(1/2)^n)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Z.le P.le n) (abs_nonneg _)
  have Q:(∑'n:ℕ,(0:ℝ)^n*a n)= -1/5:=by rw [tsum_eq_single 0 (fun n h↦by simp [h])];norm_num [a,carry_zero]
  rw [←Q];apply D.congr';filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num:(0:ℝ)<1))] with z Z P;exact (tree_series (le_of_lt Z) P).tsum_eq

def treeSlope (z:ℝ):=24*(2*z-5)/z^6*L z-2*(3*z^3-56*z^2+114*z-60)/(z^5*(z-1)^2)

theorem tree_jet {z:ℝ}(p:0<z)(h:z<1):HasDerivAt tc (treeSlope z) z:=by
  have I:=hasDerivAt_id z
  have Ld:HasDerivAt L ((1-z)⁻¹) z:=by
    apply (((I.const_sub 1).log (sub_pos.mpr h).ne').neg).congr_deriv;simp [div_eq_mul_inv]
  have Z:HasDerivAt (fun z:ℝ↦z^2-12*z+12) (2*z-12) z:=by
    apply (((I.pow 2).sub (I.const_mul 12)).add_const 12).congr_deriv;simp <;>ring
  have F:HasDerivAt treeForm (treeSlope z) z:=by
    have A:=(((I.sub_const 2).const_mul (-12)).mul Ld)
    have B:=(((I.const_mul 2).mul Z).div (I.sub_const 1) (sub_ne_zero.mpr h.ne))
    apply ((A.add B).div (I.pow 5) (by change z^5≠0;positivity)).congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.div_apply,id_eq];unfold treeSlope
    field_simp [p.ne',sub_ne_zero.mpr h.ne,(sub_pos.mpr h).ne'];ring
  apply F.congr_of_eventuallyEq;filter_upwards [lt_mem_nhds p,gt_mem_nhds h] with x a b;exact form_tree a b

theorem ancestor_value {z:ℝ}(p:0<z)(h:z<1):jetOf (tc z) (-1/5) (treeSlope z) z= -(mc z)/3:=by
  have fz:=low_form (V:=1-z) (sub_pos.mpr h) (by linarith)
  rw [sub_sub_cancel] at fz;rw [jetOf,form_tree p h,form_cross p h,fz]
  norm_num [treeSlope,treeForm,crossForm,L,lowsub,lowlog,pfx,sum_range_succ,OneLoopLC.seq,c1]
  field_simp [p.ne',sub_ne_zero.mpr h.ne,(sub_pos.mpr h).ne'];ring

theorem real_ancestor {z:ℝ}(p:0<z)(h:z<1):
    Tendsto (fun b↦(detOf tc (X (1-z) b) b-tc z)/(b*X (1-z) b))
      (𝓝[>] 0) (𝓝 (-(mc z)/3)):=by
  rw [←ancestor_value p h];exact actual_jet p h (tree_jet p h) tree_edge

#print axioms real_ancestor
end AdS5CFT4.SUSY.MixedTree

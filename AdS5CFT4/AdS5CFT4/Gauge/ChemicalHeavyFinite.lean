import AdS5CFT4.Gauge.ChemicalHeavyGas
import AdS5CFT4.Gauge.ChemicalCoulombClassical
/-! A finite collection of genuine heavy charged Gaussian species
whose W masses grow on a separated finite-color Coulomb ray.
The exact mass slopes of nondegenerate adjoint roots are
g|d_a−d_b|; light roots are intentionally excluded from the heavy
determinants. No nonperturbative thermal effective potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalHeavy
open Real Filter Finset
open scoped Topology BigOperators
structure Species where
  massSlope : ℝ
  positive : 0<massSlope
  shift : ℝ
  bosons : ℕ
  fermions : ℕ
def contribution(β R:ℝ)(S:Species):ℝ:=
  pressure β S.shift (S.massSlope*R) S.bosons S.fermions
theorem contribution_tail {β:ℝ}(hβ:0<β)(S:Species):
    Tendsto (fun R=>contribution β R S) atTop (𝓝 0):=by
  exact (actual_shifted_heavy_tail hβ S.shift S.bosons S.fermions).comp
    (tendsto_id.const_mul_atTop S.positive)
def total {ι:Type*}(β R:ℝ)(s:Finset ι)(M:ι→Species):ℝ:=
  ∑i∈s,contribution β R (M i)
theorem total_tail {ι:Type*} {β:ℝ}(hβ:0<β)(s:Finset ι)(M:ι→Species):
    Tendsto (fun R=>total β R s M) atTop (𝓝 0):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [total] using (tendsto_const_nhds : Tendsto (fun _:ℝ=>(0:ℝ)) atTop (𝓝 0))
  | insert a s ha IH =>
    have V:∀R,total β R (insert a s) M=contribution β R (M a)+total β R s M:=by
      intro R;unfold total;rw [sum_insert ha]
    have T:=(contribution_tail hβ (M a)).add IH
    simp only [zero_add] at T
    apply T.congr'
    filter_upwards with R
    exact (V R).symm
theorem positive_root_mass {n:ℕ}{g:ℝ}(hg:0<g)(i j:Fin (n+2))
    (h:AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n i≠
       AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n j):
    0<g*|AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n i-
           AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n j|:=by
  exact mul_pos hg (abs_pos.mpr (sub_ne_zero.mpr h))

def selectedGrand{ι:Type*}(n:ℕ)(g μ β offset R:ℝ)(s:Finset ι)(M:ι→Species):ℝ:=
  AdS5CFT4.Gauge.ChemicalCoulomb.grand g μ
      (fun i=>R*AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n i)
      (fun _=>0) (fun _=>0)
      (fun i=>μ*R*AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n i)
    +offset-total β R s M
theorem actual_selected_grand_scale {ι:Type*}(n:ℕ){g β:ℝ}(hg:0<g)(hβ:0<β)
    (μ offset:ℝ)(s:Finset ι)(M:ι→Species):
    Tendsto (fun R=>selectedGrand n g μ β offset R s M/R^2) atTop (𝓝 (-μ^2/g^2)):=by
  have A:=((total_tail hβ s M).const_sub offset).mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)
  simp only [sub_zero,mul_zero] at A
  have B:=A.const_add (-μ^2/g^2)
  norm_num at B
  apply B.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  unfold selectedGrand
  rw [AdS5CFT4.Gauge.ChemicalCoulomb.actual_trial_grand n hg.ne']
  field_simp [hR.ne',hg.ne'] <;>ring
#print axioms total_tail
#print axioms positive_root_mass
#print axioms actual_selected_grand_scale
end AdS5CFT4.Gauge.ChemicalHeavy

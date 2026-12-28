import AdS5CFT4.SUSY.RecombineScalarParameter
import AdS5CFT4.SUSY.RecombineScalarProjection

/-! Actual projected any fixed positive separated radial point
limit followed by actual OPE radial limit. The limits are used
in this order: a uniform shrinking-neighborhood result is not
implicitly inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.Long2222
open RChannel Filter
open scoped Topology

def scalarLongProj(d z w:ℝ)(n m:ℕ):ℝ:=
 -2*(projection n m (fullBody 0 z w (atomic d 0 z w).re)-
  projection n m (fullBody 0 z w 0))

theorem scalarLongProj_formula(d z w:ℝ)(n m:ℕ)(hm:m≤n)
 (H:(n,m)∈stressLabels):
 scalarLongProj d z w n m= -2*wardCoeff z w (n,m)*(atomic d 0 z w).re:=by
 unfold scalarLongProj
 rw [full_projected _ _ _ _ _ _ hm,full_projected _ _ _ _ _ _ hm,if_pos H,if_pos H]
 ring

theorem projected_long_wall{z w:ℝ}(hz:0<z)(hw:0<w)(hz1:z<1)(hw1:w<1)
 (n m:ℕ)(hm:m≤n)(H:(n,m)∈stressLabels):
 Tendsto (fun d:ℝ=>scalarLongProj d z w n m) (𝓝[>] 2)
  (𝓝 (scalarProj z w n m)):=by
 have E:=Complex.continuous_re.continuousAt.tendsto.comp
   (actual_long_wall_from_above hz hw hz1 hw1)
 have K:=E.const_mul (-2*wardCoeff z w (n,m))
 have G:scalarProj z w n m=scalarLongProj 2 z w n m:=rfl
 rw [G,scalarLongProj_formula _ _ _ _ _ hm H]
 apply K.congr'
 filter_upwards with d
 rw [scalarLongProj_formula _ _ _ _ _ hm H]
 rfl

theorem R84_projected_long_wall{z w:ℝ}(hz:0<z)(hw:0<w)(hz1:z<1)(hw1:w<1):
 Tendsto (fun d:ℝ=>scalarLongProj d z w 2 0) (𝓝[>] 2)
  (𝓝 (scalarProj z w 2 0)):=
 projected_long_wall hz hw hz1 hw1 2 0 (by decide) (by simp [stressLabels])

#print axioms scalarLongProj_formula
#print axioms projected_long_wall
#print axioms R84_projected_long_wall
end AdS5CFT4.SUSY.Long2222

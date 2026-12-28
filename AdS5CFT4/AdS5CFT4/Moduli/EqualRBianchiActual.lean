import AdS5CFT4.Moduli.EqualRBianchiWedge
/-! Bridge the original angular wedge ansatz directly to its actual
exterior derivative on the positive radial chart. The equality of
functions in a neighborhood is needed, not only equality of values. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open IIB.RR Finset Filter
open scoped Topology BigOperators
def dOriginalFive(L H a:ℝ)(x:Chart)(S:Sub 6):ℝ:=
  ∑i:IX,if i∈S.val then (insertionSign i (erase6 S i):ℝ)*
    deriv (fun t=>originalPolarFive L H a (Function.update x i t) (erase6 S i)) (x i) else 0
theorem actual_original_Bianchi {L H a:ℝ}{x:Chart}(lp:0<L)(rp:0<x 1)(S:Sub 6):
    dOriginalFive L H a x S=0:=by
  rw [←full_coordinate_Bianchi (L:=L) (H:=H) (a:=a) rp S]
  unfold dOriginalFive dCoordinateFive
  apply sum_congr rfl
  intro i _
  by_cases h:i∈S.val
  · rw [if_pos h,if_pos h]
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    have pp:∀ᶠ t in 𝓝 (x i),0<(Function.update x i t) 1:=by
      by_cases e:i=1
      · subst i
        simpa only [Function.update_self] using eventually_gt_nhds rp
      · filter_upwards [] with t
        simpa only [Function.update_of_ne (Ne.symm e)] using rp
    filter_upwards [pp] with t ht
    exact actual_coordinate_expansion lp ht _
  · simp [h]
#print axioms actual_original_Bianchi
end AdS5CFT4.Moduli.EqualR

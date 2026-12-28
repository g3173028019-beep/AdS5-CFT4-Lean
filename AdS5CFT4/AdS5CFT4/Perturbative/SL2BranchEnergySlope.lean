import AdS5CFT4.Perturbative.SL2FiniteGCouplingSlope

/-! Read out the actual energy derivative of that very same branch.
The bare radical derivative and the moving-root correction are both
retained, unlike a fixed-momentum differentiation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep ContinuousLinearMap
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_moving_energy_jet (branch:ℝ→ℝ){g r:ℝ}(D:HasDerivAt branch r g):
    HasDerivAt (fun a=>energy a (branch a))
      ((16*g*sin (branch g/2)^2+8*g^2*sin (branch g/2)*cos (branch g/2)*r)/energy g (branch g)) g:=by
  have H:HasDerivAt (fun a:ℝ=>sin (branch a/2)) (cos (branch g/2)*(r/2)) g:=by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (branch g/2)).comp g (D.div_const 2)
  have I:=((hasDerivAt_id g).pow 2).const_mul 16
  have J:=((I.mul (H.pow 2)).const_add 1).sqrt (by positivity:1+16*g^2*sin (branch g/2)^2≠0)
  convert J using 1
  · funext a;rfl
  · change _=(_+_)/(2*energy g (branch g))
    simp only [Pi.pow_apply,id_eq]
    field_simp [(energy_pos _ _).ne']
    ring

theorem actual_SL2_branch_energy_slope(G:ℝ)(L:ℕ)(K:capSL2 G<(L:ℝ))
    (branch:ℝ→ℝ)(C:ContinuousOn branch (Icc (-G) G))
    (B:∀g∈Icc (-G) G,branch g∈pairChart G)
    (n:ℕ)(N:∀g∈Icc (-G) G,countSL2 g L (branch g)=2*π*(n:ℝ))
    {g:ℝ}(H:|g|<G):
    HasDerivAt (fun a=>2*energy a (branch a)-2)
      (2*((16*g*sin (branch g/2)^2-8*g^2*sin (branch g/2)*cos (branch g/2)*
        countGPartial L g (branch g)/countPPartial L g (branch g))/energy g (branch g))) g:=by
  have D:=actual_SL2_branch_coupling_slope G L K branch C B n N H
  have J:=((actual_moving_energy_jet branch D).const_mul 2).sub_const 2
  convert J using 1
  ring

#print axioms actual_moving_energy_jet
#print axioms actual_SL2_branch_energy_slope
end AdS5CFT4.Perturbative.BetheFiniteG

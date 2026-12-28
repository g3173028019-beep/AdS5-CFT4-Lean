import AdS5CFT4.Moduli.CoulombBifundamentalLoopPhysical
import AdS5CFT4.Moduli.D3MagneticPairPhysical
/-! Independent cross-stack classical massless exchange readout
for the selected one-plane block magnetic eigenvalues. Only
cross-stack terms are included and the usual classical linear
source superposition is an explicit physical input. The
long-distance gravity and weak local Gaussian regimes are not
assumed identical; their quartic coefficients match exactly. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.LoopColor
open Real Filter Set Finset
open scoped Topology BigOperators

def gravityBlocks {N M:ℕ}{A:Mat N}{B:Mat M}(ha:A.IsHermitian)(hb:B.IsHermitian)
    (gs α mass t:ℝ):ℝ:=
    ∑ij:Pair N M,MagneticPair.physicalPair gs α mass (ha.eigenvalues ij.1) (hb.eigenvalues ij.2) t

private theorem sum_zero_lim {ι:Type*}(s:Finset ι)(f:ι→ℝ→ℝ)
    (T:∀j∈s,Tendsto (f j) (𝓝[≠](0:ℝ)) (𝓝 0)):
    Tendsto (fun t=>∑j∈s,f j t) (𝓝[≠]0) (𝓝 0):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s h ih=>
    simp only [sum_insert h]
    simpa using (T i (mem_insert_self _ _)).add (ih fun j hj=>T j (mem_insert_of_mem hj))

theorem actual_cross_stack_agreement {N M:ℕ}{A:Mat N}{B:Mat M}(ha:A.IsHermitian)(hb:B.IsHermitian)
    {gs α mass:ℝ}(gp:0<gs)(ap:0<α)(mp:0<mass):
    Tendsto (fun t=>(gravityBlocks ha hb gs α mass t-physicalLoop ha hb mass t)/t^4)
      (𝓝[≠] 0) (𝓝 0):=by
  have L:=sum_zero_lim (univ:Finset (Pair N M)) (fun ij t=>
    (MagneticPair.physicalPair gs α mass (ha.eigenvalues ij.1) (hb.eigenvalues ij.2) t-
      Schwinger.singleRoot mass (t*(ha.eigenvalues ij.1-hb.eigenvalues ij.2)))/t^4)
    (fun ij _=>MagneticPair.actual_gravity_W_agreement gp ap mp _ _)
  apply L.congr'
  filter_upwards [] with t
  unfold gravityBlocks physicalLoop
  rw [←sum_sub_distrib,sum_div]

theorem actual_cross_stack_colour_quartic {N M:ℕ}{A:Mat N}{B:Mat M}(ha:A.IsHermitian)(hb:B.IsHermitian)
    {gs α mass:ℝ}(gp:0<gs)(ap:0<α)(mp:0<mass):
    Tendsto (fun t=>gravityBlocks ha hb gs α mass t/t^4) (𝓝[≠] 0)
      (𝓝 (((adjOp A B)^4).trace.re/(16*π^2*mass^4))):=by
  have L:=(actual_cross_stack_agreement ha hb gp ap mp).add (actual_weak_colour_quartic ha hb mp)
  simp only [zero_add] at L
  apply L.congr'
  filter_upwards [] with t
  ring

#print axioms actual_cross_stack_agreement
#print axioms actual_cross_stack_colour_quartic
end AdS5CFT4.Moduli.CoulombBlock.LoopColor

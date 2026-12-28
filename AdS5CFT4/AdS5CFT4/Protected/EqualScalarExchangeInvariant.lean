import AdS5CFT4.Protected.EqualScalarExchangeProfile
import Mathlib.Analysis.Normed.Affine.AddTorsor
/-! Correct invariant range of two separated bulk-to-boundary legs.
v=|a-b|² K1(a)K1(b) takes exactly every value in (0,1] on the
positive Euclidean bulk chart. In particular v=1 is a genuine
regular locus, not an artificially imposed radial endpoint. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Set Witten Witten.Contact Extreme

def vPair(a b:E4)(z:ℝ)(X:E4):ℝ:=dist a b^2*uPair a b z X

theorem physical_invariant_range{a b:E4}(hab:a≠b)(X:E4){z:ℝ}(hz:0<z):
 vPair a b z X∈Ioc 0 1:=by
 have Q:0<dist a b:=dist_pos.mpr hab
 have T:dist a b≤dist X a+dist X b:=by simpa [dist_comm a X] using dist_triangle a X b
 have T2:dist a b^2≤(dist X a+dist X b)^2:=by
  exact (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).2 T
 have H:=mul_le_mul_of_nonneg_right T2 (sq_nonneg z)
 refine ⟨mul_pos (sq_pos_of_pos Q) (u_positive _ _ _ hz),?_⟩
 unfold vPair uPair
 rw [←mul_div_assoc,div_le_iff₀ (geom_positive _ _ _ hz),one_mul]
 unfold geom
 nlinarith [sq_nonneg (dist X a*dist X b-z^2)]

lemma midpoint_distances(a b:E4):
 dist (midpoint ℝ a b) a=dist a b/2∧dist (midpoint ℝ a b) b=dist a b/2:=by
 rw [dist_midpoint_left,dist_midpoint_right]
 norm_num
 <;>ring

lemma midpoint_invariant(a b:E4)(z:ℝ):
 vPair a b z (midpoint ℝ a b)=dist a b^2*z^2/((dist a b/2)^2+z^2)^2:=by
 unfold vPair uPair geom
 rw [(midpoint_distances a b).1,(midpoint_distances a b).2,sq]
 ring

theorem invariant_maximum{a b:E4}(hab:a≠b):
 vPair a b (dist a b/2) (midpoint ℝ a b)=1:=by
 rw [midpoint_invariant]
 field_simp [(dist_pos.mpr hab).ne']
 <;>ring

theorem every_invariant{a b:E4}(hab:a≠b){v:ℝ}(hv:v∈Ioc 0 1):
 ∃z:ℝ,0<z∧vPair a b z (midpoint ℝ a b)=v:=by
 let F:=fun z:ℝ=>vPair a b z (midpoint ℝ a b)
 have Q:0<dist a b:=dist_pos.mpr hab
 have C:Continuous F:=by
   have E:F=fun z=>dist a b^2*z^2/((dist a b/2)^2+z^2)^2:=by funext z;exact midpoint_invariant _ _ _
   rw [E]
   have N:Continuous (fun z:ℝ=>dist a b^2*z^2):=continuous_const.mul (continuous_id.pow 2)
   have D:Continuous (fun z:ℝ=>((dist a b/2)^2+z^2)^2):=(continuous_const.add (continuous_id.pow 2)).pow 2
   exact N.div D (fun z=>pow_ne_zero _ (by positivity))
 have A:F 0=0:=by unfold F;rw [midpoint_invariant];simp
 have B:F (dist a b/2)=1:=invariant_maximum hab
 obtain ⟨z,hz,e⟩:=intermediate_value_Icc (show 0≤dist a b/2 by positivity) C.continuousOn
   (show v∈Icc (F 0) (F (dist a b/2)) by rw [A,B];exact ⟨hv.1.le,hv.2⟩)
 have hzn:z≠0:=by intro E;subst z;rw [A] at e;exact hv.1.ne' e.symm
 exact ⟨z,lt_of_le_of_ne hz.1 hzn.symm,e⟩

#print axioms physical_invariant_range
#print axioms invariant_maximum
#print axioms every_invariant
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair

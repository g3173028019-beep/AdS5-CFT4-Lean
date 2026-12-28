import AdS5CFT4.Protected.SO6SingletPhysicalPoleRank
/-! Compare the two separately controlled weak/strong corners of
the planar O2×O2 lowest scalar double-trace singlet family.
Weak result: historical actual four-state D2 root scaling.
Strong result: independent SUSY.TwistFour all-spin long-block
Mellin residue, gamma_(0,l)=-24/[(l+1)(l+6)c], here l=0.
The strong tree input uses c=N²/4; the alternate exact SU central
charge gives the same leading 1/N² coefficient. This is not
a finite-coupling interpolation or a proof of level persistence. -/
noncomputable section
namespace AdS5CFT4.Protected.SingletResolve
open Filter Real
open scoped Topology

def weakShift(lam:ℝ)(n:ℕ)(y:ℕ→ℝ):ℝ:=lam/(8*π^2)*(inverseRank n*y n)
def strongShift(c:ℝ):ℝ:= -24/(1*6*c)
def weakCorner(lam:ℝ):ℝ:= -5*lam/(2*π^2)

theorem weak_corner_rank_limit(lam:ℝ)(y:ℕ→ℝ)
 (B:∀n:ℕ,4≤n→|y n+20|≤2000*inverseRank n):
 Tendsto (fun n:ℕ=>(n:ℝ)^2*weakShift lam n y) atTop (𝓝 (weakCorner lam)):=by
 have Q:= (actual_scaled_root_limit y B).const_mul (lam/(8*π^2))
 rw [show (lam/(8*π^2))*(-20)=weakCorner lam by unfold weakCorner;ring] at Q
 apply Q.congr'
 filter_upwards [eventually_ge_atTop 1] with n hn
 unfold weakShift inverseRank
 field_simp [show (n:ℝ)≠0 by exact_mod_cast (show n≠0 by omega),Real.pi_ne_zero]

theorem strong_tree_corner(n:ℝ)(h:n≠0):
 n^2*strongShift (n^2/4)= -16:=by
 unfold strongShift;field_simp [h]
 ring

theorem same_leading_scalar_shift(n:ℝ)(h:1<n):
 strongShift ((n^2-1)/4)= -16/(n^2-1):=by
 unfold strongShift
 have H:n^2-1≠0:=by nlinarith
 field_simp [H]
 ring

#print axioms weak_corner_rank_limit
#print axioms strong_tree_corner
#print axioms same_leading_scalar_shift
end AdS5CFT4.Protected.SingletResolve

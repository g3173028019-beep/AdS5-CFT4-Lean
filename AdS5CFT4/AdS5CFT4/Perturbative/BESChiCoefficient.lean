import AdS5CFT4.Perturbative.BESDressingWeak
/-! Selected χ₂₃ coefficient in a fixed inverse-coupling convention. See arXiv:0906.4062v3. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def spectralDifference (a b:ℝ):ℝ:=(a-b)/(a^2*b^2)
def chi23 (g a b:ℝ):ℝ:= -(actualC23 g/2)*(1/((a/g)*(b/g)^2)-1/((a/g)^2*(b/g)))
theorem actual_chi_scale (g a b:ℝ) (G:g≠0) (A:a≠0) (B:b≠0):
    chi23 g a b/g^6= -(spectralDifference a b/2)*(actualC23 g/g^3):=by
  unfold chi23 spectralDifference;field_simp [G,A,B] <;>ring
def readSecond (g a b:ℝ):ℝ:=(chi23 g a b/g^6+2*zeta 3*spectralDifference a b)/g^2
theorem controlled_chi_second (g a b:ℝ) (G:g≠0) (A:a≠0) (B:b≠0):
    |readSecond g a b-20*zeta 5*spectralDifference a b|≤1680*g^2*zeta 7*|spectralDifference a b|:=by
  unfold readSecond;rw [actual_chi_scale _ _ _ G A B]
  have E:((-(spectralDifference a b/2)*(actualC23 g/g^3)+2*zeta 3*spectralDifference a b)/g^2-
      20*zeta 5*spectralDifference a b)= (-(spectralDifference a b/2)/g^2)*(actualC23 g/g^3-(4*zeta 3-40*g^2*zeta 5)):=by
    field_simp [G];ring
  rw [E,abs_mul,abs_div,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg g)]
  calc _≤(|spectralDifference a b|/2/g^2)*(3360*g^4*zeta 7):=
          mul_le_mul_of_nonneg_left (actual_first_two g G) (by positivity)
       _=_:=by field_simp [G] <;>ring
theorem chi_sign_distinct (a b:ℝ) (A:a≠0) (B:b≠0) (NE:a≠b):
    20*zeta 5*spectralDifference a b≠ -(20*zeta 5*spectralDifference a b):=by
  have D:spectralDifference a b≠0:=div_ne_zero (sub_ne_zero.mpr NE) (mul_ne_zero (pow_ne_zero _ A) (pow_ne_zero _ B))
  have H:20*zeta 5*spectralDifference a b≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (zetaPos (s:=5) (by decide)).ne') D
  intro E;apply H;linarith
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.controlled_chi_second
#print axioms AdS5CFT4.Perturbative.BES.chi_sign_distinct

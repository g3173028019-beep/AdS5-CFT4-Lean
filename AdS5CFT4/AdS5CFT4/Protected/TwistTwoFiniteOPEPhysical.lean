import AdS5CFT4.Protected.TwistTwoFiniteOPELowSpins
import AdS5CFT4.Protected.SL2IdenticalOPELog
/-! Bind the dimensionless leading-twist projection to the earlier
measured finite-color normalized Wick three-point tensor and
one-loop anomalous weight. The block normalization factor is fixed
by the two mixed-leg flavor projections and collinear tensor
powers; the ratio b_j is independent of the tensor basis. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Real Finset
open AdS5CFT4.Protected.HighSpin.Identical

theorem tree_unit_binding (N m:ℕ)(hN:2≤N):
 unitSL2Square N 2 m=(2:ℝ)^(2*m+2)*treeA (2*m)/((N:ℝ)^2-1):=by
 unfold unitSL2Square treeA
 push_cast
 rw [show 2*(2*m)=4*m by omega,pow_succ (2:ℝ) (2*m+1)]
 have H:0<((4*m).choose (2*m):ℝ):=by exact_mod_cast (Nat.choose_pos (show 2*m≤4*m by omega))
 have E:0<(N:ℝ)^2-1:=by nlinarith [show (2:ℝ)≤N by exact_mod_cast hN]
 field_simp [H.ne',E.ne']

lemma harmonic_cast(j:ℕ):harmonic1 j=(_root_.harmonic j:ℝ):=by
 simp [harmonic1,_root_.harmonic,one_div,Rat.cast_sum,Rat.cast_inv,Nat.cast_add]

theorem half_twist_binding(m:ℕ):
 ((8*π^2)*anomalousSlope m)/2=2*harmonic1 (2*m):=by
 rw [physical_slope,harmonic_cast]
 field_simp [Real.pi_ne_zero]
 ring

theorem actual_finite_ratios{N:ℕ}(hN:2≤N)(b:ℕ→ℝ)
 (matched:∀m,finiteRow b (2*m)=measuredFinite (2*m)):
 b 1/(8*π^2)*(N:ℝ)= -3*N/(8*π^2) ∧
 b 2/(8*π^2)*(N:ℝ)= -(1025:ℝ)*N/(2016*π^2) ∧
 b 3/(8*π^2)*(N:ℝ)= -(3871:ℝ)*N/(6600*π^2):=by
 obtain ⟨_,A,B,C⟩:=measured_spin0123 b matched
 rw [A,B,C]
 ring_nf <;> simp

#print axioms tree_unit_binding
#print axioms half_twist_binding
#print axioms actual_finite_ratios
end AdS5CFT4.Protected.HighSpin.FiniteOPE

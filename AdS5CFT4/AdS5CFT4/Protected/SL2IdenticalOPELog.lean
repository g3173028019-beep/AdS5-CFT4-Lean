import AdS5CFT4.Protected.SL2IdenticalLocalDictionary

/-! Selected leading-twist even-spin SL(2) OPE logarithm, with genuine
arbitrary-charge normalized external color states. The tree
coefficient has its two identical-letter Wick normalization. The
independent standard planar one-loop kernel fixes the leading
anomalous twist, not its nonplanar/higher-order generalization.
The finite nonlogarithmic coupling correction is separate. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Identical
open Real MvPolynomial RoundFive OneBridge S5Packet
open AdS5CFT4.Perturbative.SL2 (oneLoop)
open scoped Classical

lemma actual_unit_external_pair{N p:ℕ}(F:ThreeEdgeAngular.Col N)(HF:F.IsHomogeneous p)(a b:Six)(κ:ℝ)
 (measured:Gaussian.inner F F=1)(source:WickReal.Frame.pairing a b=(κ:ℂ)):
 Gaussian.inner (weightedLift a F) (weightedLift b F)=(longTwo p κ:ℂ):=by
 rw [actual_weighted_Gram _ _ _ _ p HF,source,measured,mul_one,longTwo]
 norm_cast

def unitSL2Square(N p m:ℕ):ℝ:=2^(2*m+1)*(p:ℝ)^2/(((N:ℝ)^2-1)*((4*m).choose (2*m):ℝ))
theorem finite_color_unit_square(hN:2≤N)(p m:ℕ){κ:ℝ}(hκ:0<κ):
 normalizedSpinSquare (N^2-1) p (2*m) κ=unitSL2Square N p m:=by
 have H:1<N^2:=by nlinarith
 rw [actual_normalized_SL2_OPE _ _ _ (Nat.sub_pos_of_lt H) hκ,unitSL2Square,Nat.cast_sub H.le]
 push_cast
 rw [show 2*(2*m)=4*m by omega]

def anomalousSlope(m:ℕ):ℝ:=oneLoop 1 (2*m)
lemma physical_slope(m:ℕ):anomalousSlope m=(_root_.harmonic (2*m):ℝ)/(2*π^2):=by unfold anomalousSlope oneLoop;ring
lemma short_spin_zero:anomalousSlope 0=0:=by norm_num [anomalousSlope,oneLoop,_root_.harmonic]
lemma first_long_spin:anomalousSlope 1=3/(4*π^2):=by norm_num [anomalousSlope,oneLoop,_root_.harmonic,Finset.sum_range_succ];ring

def leadingSpin(N p m:ℕ)(u lam:ℝ):ℝ:=unitSL2Square N p m*u^(1+lam*anomalousSlope m/2)

theorem selected_even_spin_log(N p m:ℕ){u:ℝ}(hu:0<u):
 HasDerivAt (leadingSpin N p m u)
 (unitSL2Square N p m*u*(_root_.harmonic (2*m):ℝ)/(4*π^2)*log u) 0:=by
 have E:HasDerivAt (fun g:ℝ=>log u*(1+g*anomalousSlope m/2)) (log u*anomalousSlope m/2) 0:=by
  convert (((((hasDerivAt_id (0:ℝ)).mul_const (anomalousSlope m)).div_const 2).const_add 1).const_mul (log u)) using 1
  · funext g;simp
  · ring
 have H:=E.exp.const_mul (unitSL2Square N p m)
 simp only [zero_mul,zero_div,add_zero,mul_one,Real.exp_log hu] at H
 convert H using 1
 · funext g;unfold leadingSpin;rw [Real.rpow_def_of_pos hu]
 · rw [physical_slope];ring

#print axioms actual_unit_external_pair
#print axioms finite_color_unit_square
#print axioms first_long_spin
#print axioms selected_even_spin_log
end AdS5CFT4.Protected.HighSpin.Identical

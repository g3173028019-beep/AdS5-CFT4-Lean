import AdS5CFT4.Protected.Mixed3344DoubleMeasure
import AdS5CFT4.Protected.Cubic3333Free

/-! Absolute normalized selected 3344 coefficient, with original 3,3
cubic and measured 4,4 monic single-particle insertions. The graph is
G12·G13²·G24²·G34²; the pair of lines on every repeated edge is counted
by the actual original matrix Gaussian moment. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Finset
open AdS5CFT4.Protected.OneBridge (spo4 actual_spo_norm spoCoefficient rank_sum_ne tTrace su_norm4)
variable {N:ℕ}

def alignedMixed(i j k:I N):ℂ:=∑u:I N,∑v:I N,D i v u*quarticTensor j k (swap u) (swap v)

lemma mixed_aligned(i j k:I N):alignedMixed i j k=rawTwoBridge i j k:=by
 unfold alignedMixed rawTwoBridge
 conv_lhs => rw [←Equiv.sum_comp (swapEquiv N)]
 rfl

lemma bridge_swap(i j k:I N):rawTwoBridge i j k=rawTwoBridge i k j:=by
 unfold rawTwoBridge
 simp_rw [q_swap12 j k]

lemma natural_network(N:ℕ):
 (∑i:I N,∑j:I N,∑k:I N,rawTwoBridge i j k*rawTwoBridge (swap i) (swap j) (swap k))=mixedDoubleNetwork N:=by
 unfold mixedDoubleNetwork
 apply sum_congr rfl;intro i hi
 conv_rhs => rw [←Equiv.sum_comp (swapEquiv N)]
 apply sum_congr rfl;intro j hj
 apply sum_congr rfl;intro k hk
 change rawTwoBridge i j k*rawTwoBridge (swap i) (swap j) (swap k)=rawTwoBridge i k j*rawTwoBridge (swap i) (swap j) (swap k)
 rw [bridge_swap i j k]

lemma sum_seven{ι:Type*}[Fintype ι](f:(Fin 7→ι)→ℂ):
 ∑x,f x=∑a:ι,∑b:ι,∑c:ι,∑d:ι,∑e:ι,∑g:ι,∑h:ι,f ![a,b,c,d,e,g,h]:=by
 simp_rw [sum_cons]
 simp only [Fintype.sum_unique]
 rfl

lemma actual_seven_network(N:ℕ):(∑c:SevenColor N,mixedWeight c c)=mixedDoubleNetwork N:=by
 rw [sum_seven,←natural_network]
 simp_rw [←mixed_aligned]
 unfold alignedMixed
 simp_rw [sum_mul,mul_sum]
 rfl

def rawSelected(N:ℕ):ℂ:=3^2*6^2*sevenMeasure N

theorem selected_actual_measure(hN:N≠0):rawSelected N=2592*(monicBridge N)^2*colorNorm N:=by
 rw [rawSelected,actual_seven_measure,actual_seven_network,mixed_double_network hN]
 ring

def norm4monic(N:ℕ):ℂ:=Gaussian.inner (spo4 N) (spo4 N)

lemma rank4_factors{N:ℕ}(hN:4≤N):(N:ℂ)^2-9≠0:=by
 have H:(4:ℝ)≤N:=by exact_mod_cast hN
 have R:0<(N:ℝ)^2-9:=by nlinarith
 exact_mod_cast R.ne'

/-- Finite rank monic single-particle coefficient of the selected
connected mixed four-point covariance monomial x². -/
theorem actual_3344_selected{N:ℕ}(hN:4≤N):rawSelected N/(norm3 N*norm4monic N)=
 12*(N:ℂ)^2*((N:ℂ)^2-9)/(((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2+1)):=by
 have P:0<N:=by omega
 obtain ⟨A,B,C⟩:=rank_factors (show 3≤N by omega)
 rw [selected_actual_measure P.ne',norm3_color N P,norm4monic,actual_spo_norm P,actual_color_norm P.ne',factor2,monicBridge]
 field_simp [A,B,C,rank4_factors hN,rank_sum_ne N];ring

/-- The same actual cubic–quartic two-bridge operator trace before and after
monic projection differ by the fixed measured double-trace correction. -/
theorem monic_vs_raw(hN:N≠0)(A B C:M N)(hA:Matrix.trace A=0)(hB:Matrix.trace B=0)(hC:Matrix.trace C=0):
 Matrix.trace (projected A*spoJ B C)-Matrix.trace (projected A*quarticJ B C)=
 -(2/3:ℂ)*spoCoefficient N*cubic A B C:=by
 rw [projected_monic hN A B C hA hB hC,projected_quartic hN A B C hA hB hC,monicBridge,spoCoefficient]
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 field_simp [H,rank_sum_ne N];ring

#print axioms actual_seven_network
#print axioms actual_3344_selected
#print axioms monic_vs_raw
end AdS5CFT4.Protected.CubicColor

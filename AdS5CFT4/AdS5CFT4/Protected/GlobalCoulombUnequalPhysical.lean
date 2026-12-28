import AdS5CFT4.Protected.GlobalCoulombUnequal
import AdS5CFT4.Protected.GlobalCoulombPair
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Real MeasureTheory
open scoped Interval
theorem cross_diagonal_pair{L c:ℝ}(hL:0<L)(hc:0<c)(k n:ℕ):
 (∫x in (0:ℝ)..1,mixedDensity L c k k n n x)=pairEnergy L c k n 2:=by
 rw [physical_cross_energy hL hc,(physical_pair hL hc k n).2.2]
 field_simp [hL.ne',area_pos.ne',show (0:ℝ)<(n:ℝ)+n+3 by positivity,show (0:ℝ)<2*(n:ℝ)+3 by positivity] <;> ring
theorem D3_cross_energy{L c:ℝ}(hL:0<L)(hc:0<c){N:ℕ}(hN:0<N)
 (normalization:c=8*π^2*L/(N:ℝ)^2)(Q R:ℝ)(k l:ℕ):
 (∫x in (0:ℝ)..1,mixedDensity L c Q R (k+2) (l+2) x)=2*Q*R*((k:ℝ)+3)*((l:ℝ)+3)/(((k:ℝ)+l+7)*(N:ℝ)^2):=by
 rw [physical_cross_energy hL hc,normalization]
 unfold angularArea
 push_cast
 field_simp [pi_ne_zero,hL.ne',show (N:ℝ)≠0 by exact_mod_cast hN.ne',show 0<(k:ℝ)+l+7 by positivity,show 0<(k:ℝ)+2+((l:ℝ)+2)+3 by positivity] <;>ring
#print axioms cross_diagonal_pair
#print axioms D3_cross_energy
end AdS5CFT4.Protected.GlobalCoulomb

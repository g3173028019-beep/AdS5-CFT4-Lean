import AdS5CFT4.Protected.HiddenTenTwistEightLoopMonodromy
import AdS5CFT4.SUSY.PositiveGaussKernels
/-! Full leading collinear profile of the selected twist-eight
spin-zero primary. Equal pairs of external half-BPS weights
have the same chiral Gauss function F_6(1−V). This uses the
physical long superblock assignment previously checked in
BlockJet; other twists, spins, descendant powers are absent. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.EightLoop
open Real Filter Finset
open scoped Topology
open AdS5CFT4.SUSY.PositiveBlock

def wave(V:ℝ):ℝ:=series 6 (1-V)
def primaryCut(p q:Fin 3)(V:ℝ):ℝ:=cut p q*wave V
def primaryBranch(p q:Fin 3)(U V e:ℝ):ℝ:=U^4*wave V*mixedDisco p q (log U) e

theorem wave_measured {V:ℝ}(h:0<V)(h':V≤1):
 HasSum (fun m:ℕ=>(1-V)^m*coeff 6 m) (wave V) ∧ 1≤wave V:=by
 exact ⟨real_sum (by norm_num) (by linarith) (by linarith),
        one_le_series (by norm_num) (by linarith) (by linarith)⟩

theorem wave_origin:wave 1=1:=by
 unfold wave series
 rw [sub_self,tsum_eq_single 0]
 · simp [coeff]
 · intro n hn;simp [zero_pow hn]

theorem actual_collinear_dDisc(p q:Fin 3)(U V:ℝ):
 Tendsto (fun e=>primaryBranch p q U V e/e^2) (𝓝[≠] 0)
   (𝓝 (4*π^2*U^4*primaryCut p q V)):=by
 have H:=(tendsto_const_nhds (x:=U^4*wave V)).mul (actual_mixed_dDisc p q (log U))
 convert H using 1
 · funext e;unfold primaryBranch;ring
 · unfold primaryCut;ring

theorem wave_sign(p q:Fin 3){V:ℝ}(h:0<V)(h':V≤1):
 (0<primaryCut p q V ↔ 0<cut p q) ∧
 (primaryCut p q V<0 ↔ cut p q<0):=by
 have W:0<wave V:=lt_of_lt_of_le (by norm_num) (wave_measured h h').2
 unfold primaryCut
 refine ⟨mul_pos_iff_of_pos_right W,?_⟩
 constructor
 · intro A
   by_contra! hcut
   have B:=mul_nonneg hcut (le_of_lt W)
   exact (not_lt_of_ge B) A
 · intro A;exact mul_neg_of_neg_of_pos A W

#print axioms wave_measured
#print axioms actual_collinear_dDisc
#print axioms wave_sign
end AdS5CFT4.Protected.HiddenTen.EightLoop

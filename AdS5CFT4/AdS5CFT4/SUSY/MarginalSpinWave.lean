import AdS5CFT4.SUSY.MarginalSpinCircle
import AdS5CFT4.SUSY.MarginalSpinPositive
import Mathlib.Analysis.Normed.Ring.InfiniteSum
/-! Actual product of the two unequal DO seeds on the direct
Euclidean radial circle. Their frequency difference is ℓ+1+i−j,
with absolute double-series convergence on each 0<r<1. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Blocks
open scoped Topology ComplexConjugate

def pairMass(d:Packet)(r:ℝ)(p:ℕ×ℕ):ℝ:=A d p.1*B d p.2*r^(p.1+p.2)
def freq(d:Packet)(p:ℕ×ℕ):ℝ:=(d.spin:ℝ)+1+p.1-p.2
def pairWave(d:Packet)(r θ:ℝ)(p:ℕ×ℕ):ℂ:=
 (pairMass d r p:ℂ)*cis (freq d p*θ)
def pairSin(d:Packet)(r θ:ℝ)(p:ℕ×ℕ):ℝ:=pairMass d r p*Real.sin (freq d p*θ)
lemma pairMass_nonneg(d:Packet){r:ℝ}(hr:0≤r)(p:ℕ×ℕ):0≤pairMass d r p:=by
 unfold pairMass A B
 positivity [coeff_nonneg (h_pos d) (shiftParam d) p.1,coeff_nonneg (g_pos d) (shiftParam d) p.2]
lemma pairMass_summable(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1):Summable (pairMass d r):=by
 have X:=actual_mixedGauss_real_summable (h_pos d) (shiftParam d) hr hr1
 have Y:=actual_mixedGauss_real_summable (g_pos d) (shiftParam d) hr hr1
 have S:=X.mul_of_nonneg Y (fun i=>mul_nonneg (coeff_nonneg (h_pos d) _ _) (pow_nonneg hr i))
    (fun i=>mul_nonneg (coeff_nonneg (g_pos d) _ _) (pow_nonneg hr i))
 apply S.congr
 intro p
 unfold pairMass A B
 rw [pow_add]
 ring
lemma pairWave_abs(d:Packet){r:ℝ}(hr:0≤r)(θ:ℝ)(p:ℕ×ℕ):‖pairWave d r θ p‖=pairMass d r p:=by
 unfold pairWave
 rw [norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (pairMass_nonneg d hr p)]
lemma pairSin_abs(d:Packet){r:ℝ}(hr:0≤r)(θ:ℝ)(p:ℕ×ℕ):‖pairSin d r θ p‖≤pairMass d r p:=by
 unfold pairSin
 rw [norm_mul,Real.norm_of_nonneg (pairMass_nonneg d hr p)]
 exact mul_le_of_le_one_right (pairMass_nonneg d hr p) (by simpa [Real.norm_eq_abs] using abs_sin_le_one (freq d p*θ))
lemma pairWave_summable(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1)(θ:ℝ):
 Summable (fun p=>‖pairWave d r θ p‖):=by
 simp_rw [pairWave_abs d hr]
 exact pairMass_summable d hr hr1
lemma pairSin_summable(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1)(θ:ℝ):Summable (fun p=>‖pairSin d r θ p‖):=
 (pairMass_summable d hr hr1).of_nonneg_of_le (fun _=>norm_nonneg _) (pairSin_abs d hr θ)

lemma h_g_sum(d:Packet):h d+g d=d.dim-1:=by unfold h g;ring
lemma actual_pair_seed_cell(d:Packet){r:ℝ}(hr:0<r)(θ:ℝ)(p:ℕ×ℕ):
 seedCell (h d) (shiftParam d) r θ p.1 * seedCell (g d) (shiftParam d) r (-θ) p.2=
 ((r^(d.dim-1):ℝ):ℂ)*pairWave d r θ p:=by
 unfold seedCell pairWave pairMass A B
 rw [←h_g_sum,Real.rpow_add hr,pow_add]
 have E:freq d p*θ=(h d+p.1)*θ+(g d+p.2)*(-θ):=by unfold freq;rw [hg_relation];ring
 rw [E,cis_add]
 push_cast
 ring
theorem actual_pair_seed_product(d:Packet){r θ:ℝ}(hr:0<r)(hr1:r<1)(hθ:-π<θ∧θ<π):
 seed (shiftParam d) (shiftParam d) (h d) (circle r θ)*
   seed (shiftParam d) (shiftParam d) (g d) (circle r (-θ))=
 ((r^(d.dim-1):ℝ):ℂ)*∑'p:ℕ×ℕ,pairWave d r θ p:=by
 have H:=actual_circle_seed (h_pos d) (shiftParam d) hr hr1 ⟨hθ.1,hθ.2.le⟩
 have J:=actual_circle_seed (g_pos d) (shiftParam d) hr hr1 (θ:= -θ) ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
 rw [←H.tsum_eq,←J.tsum_eq,tsum_mul_tsum_of_summable_norm
     (actual_circle_seed_abs (h_pos d) hr.le hr1 _ _)
     (actual_circle_seed_abs (g_pos d) hr.le hr1 _ _),←tsum_mul_left]
 exact tsum_congr (actual_pair_seed_cell d hr θ)
lemma pairWave_conj(d:Packet)(r θ:ℝ)(p:ℕ×ℕ):conj (pairWave d r θ p)=pairWave d r (-θ) p:=by
 unfold pairWave
 rw [map_mul,Complex.conj_ofReal,cis_neg]
 congr 2
 ring
lemma pairWave_im(d:Packet)(r θ:ℝ)(p:ℕ×ℕ):(pairWave d r θ p).im=pairSin d r θ p:=by
 unfold pairWave pairSin
 rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,cis_im]
 ring
#print axioms actual_pair_seed_product
#print axioms pairSin_summable
end AdS5CFT4.SUSY.MarginalSpin

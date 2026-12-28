import AdS5CFT4.SUSY.RadialDuhamelDividedDifference
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Basic
/-! Countable energy packets at a fixed physical coupling.
Two external radial smearings move exactly to the measured
matrix source Cσ=e^{-σH} C e^{-σH}. Assume this ACTUAL smeared
source has square-summable entries and the unsmeared source
vectors are square summable. These explicit regulated inputs,
not unsmeared QFT Hilbert--Schmidt regularity, justify the
countable Duhamel pair sum including degenerate energies. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open Real Complex BigOperators

def smearFactor(E:ℕ→ℝ)(σ:ℝ)(i:ℕ):ℝ:=Real.exp (-σ*E i)
def smearVector(E:ℕ→ℝ)(σ:ℝ)(v:ℕ→ℂ)(i:ℕ):ℂ:=(smearFactor E σ i:ℂ)*v i
def smearSource(E:ℕ→ℝ)(σ:ℝ)(C:ℕ→ℕ→ℂ)(i j:ℕ):ℂ:=
  (smearFactor E σ i:ℂ)*C i j*(smearFactor E σ j:ℂ)

def smearedPair(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ:ℝ)(p:ℕ×ℕ):ℂ:=
  star (smearVector E σ u p.1)*
  ((2*π^2:ℝ)*C p.1 p.2*(transitionKernel τ (E p.1) (E p.2):ℂ))*
  smearVector E σ v p.2

theorem actual_smeared_source_read(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(σ:ℝ)(i j:ℕ):
    smearSource E σ C i j=(Real.exp (-σ*(E i+E j)):ℂ)*C i j:=by
  unfold smearSource smearFactor
  calc
    _=C i j*((Real.exp (-σ*E i):ℂ)*(Real.exp (-σ*E j):ℂ)):=by ring
    _=_:=by rw [←Complex.ofReal_mul,←Real.exp_add,show -σ*E i + -σ*E j= -σ*(E i+E j) by ring];ring

theorem actual_smeared_pair_read(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ:ℝ)(p:ℕ×ℕ):
    smearedPair E C u v σ τ p=
      star (u p.1)*((2*π^2:ℝ)*smearSource E σ C p.1 p.2*
        (transitionKernel τ (E p.1) (E p.2):ℂ))*v p.2:=by
  unfold smearedPair smearSource smearVector
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem actual_smeared_pair_major(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ)
    (hτ:0≤τ)(G:∀i,a≤E i)(p:ℕ×ℕ):
    ‖smearedPair E C u v σ τ p‖≤(π^2*τ*Real.exp (-τ*a))*
      (Complex.normSq (smearSource E σ C p.1 p.2)+Complex.normSq (u p.1)*Complex.normSq (v p.2)):=by
  rw [actual_smeared_pair_read]
  have K:=transitionKernel_upper τ (E p.1) (E p.2) a hτ (G p.1) (G p.2)
  have N:=transitionKernel_nonneg τ (E p.1) (E p.2) hτ
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg π),abs_of_nonneg N,Complex.normSq_eq_norm_sq]
  let x:=‖u p.1‖*‖v p.2‖
  let y:=‖smearSource E σ C p.1 p.2‖
  have X:0≤x:=by unfold x;positivity
  have Y:0≤y:=norm_nonneg _
  have T:2*x*y≤x^2+y^2:=by nlinarith [sq_nonneg (x-y)]
  calc
    _=(2*π^2*x*y)*transitionKernel τ (E p.1) (E p.2):=by unfold x y;ring
    _≤(2*π^2*x*y)*(τ*Real.exp (-τ*a)):=mul_le_mul_of_nonneg_left K (by positivity)
    _=(π^2*τ*Real.exp (-τ*a))*(2*x*y):=by ring
    _≤(π^2*τ*Real.exp (-τ*a))*(x^2+y^2):=mul_le_mul_of_nonneg_left T (by positivity)
    _=_:=by unfold x y;ring

theorem actual_smeared_pair_abs_summable(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ)
    (hτ:0≤τ)(G:∀i,a≤E i)
    (SU:Summable (fun i=>Complex.normSq (u i)))
    (SV:Summable (fun i=>Complex.normSq (v i)))
    (SC:Summable (fun p:ℕ×ℕ=>Complex.normSq (smearSource E σ C p.1 p.2))):
    Summable (fun p:ℕ×ℕ=>‖smearedPair E C u v σ τ p‖):=by
  have SVU:=SU.mul_of_nonneg SV (fun i=>Complex.normSq_nonneg _) (fun j=>Complex.normSq_nonneg _)
  have M:Summable (fun p:ℕ×ℕ=>(π^2*τ*Real.exp (-τ*a))*
      (Complex.normSq (smearSource E σ C p.1 p.2)+Complex.normSq (u p.1)*Complex.normSq (v p.2))):=
    (SC.add SVU).mul_left _
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (actual_smeared_pair_major E C u v σ τ a hτ G) M

#print axioms actual_smeared_pair_read
#print axioms actual_smeared_pair_abs_summable
end AdS5CFT4.SUSY.RadialDuhamel

import AdS5CFT4.Perturbative.CuspLadderRung
import AdS5CFT4.Perturbative.CuspLadderSeparation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Arbitrary regular real geometric angle, in the selected scalar
ladder double-scaling theory. The original derived Schrödinger
operator is -∂²-κ pφ, pφ=kernel(1,φ)(x,0). We construct a literal
Rayleigh infimum on real differentiable square-integrable trial
functions, not assume a trial eigenstate. The usual spectral
ground/variational identification is a physics input; no complete
nonladder SYM or arbitrary angle normalizable eigenbasis claimed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def shape(φ x:ℝ):ℝ:=kernel 1 φ (x,0)
def peak(φ:ℝ):ℝ:=1/(8*(1+cos φ))

theorem shape_cont {φ:ℝ}(P:-1<cos φ):Continuous (shape φ):=
  (kernel_cont 1 φ P).comp (continuous_id.prodMk continuous_const)

theorem shape_bound {φ:ℝ}(P:-1<cos φ)(x:ℝ):0≤ shape φ x ∧ shape φ x≤ peak φ:=
  rung_bound 1 φ (by norm_num) P (x,0)

theorem shape_zero(φ:ℝ):shape φ 0=peak φ:=by simp [shape,kernel,peak]

theorem peak_pos {φ:ℝ}(P:-1<cos φ):0<peak φ:=by
  unfold peak
  exact div_pos one_pos (by linarith)

theorem shape_pos {φ:ℝ}(P:-1<cos φ)(x:ℝ):0<shape φ x:=by
  unfold shape kernel
  exact div_pos one_pos (mul_pos (by norm_num) (cylinder_den_pos φ _ P))

structure Trial where
  f:ℝ→ℝ
  v:ℝ→ℝ
  jet:∀x:ℝ,HasDerivAt f (v x) x
  norm_L1:Integrable (fun x=>f x^2)
  kinetic_L1:Integrable (fun x=>v x^2)
  norm_pos:0<∫x:ℝ,f x^2

def trialNorm(F:Trial):ℝ:=∫x:ℝ,F.f x^2
def kinetic(F:Trial):ℝ:=(∫x:ℝ,F.v x^2)/trialNorm F
def potential(φ:ℝ)(F:Trial):ℝ:=(∫x:ℝ,shape φ x*F.f x^2)/trialNorm F
def rayleigh(κ φ:ℝ)(F:Trial):ℝ:=kinetic F-κ*potential φ F

theorem actual_potential_L1 {φ:ℝ}(P:-1<cos φ)(F:Trial):
    Integrable (fun x=>shape φ x*F.f x^2):=by
  apply (F.norm_L1.const_mul (peak φ)).mono'
  · exact (((shape_cont P).mul ((continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)).pow 2)).aestronglyMeasurable)
  · apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (mul_nonneg (shape_bound P x).1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (shape_bound P x).2 (sq_nonneg _)

theorem kinetic_nonneg(F:Trial):0≤kinetic F:=by
  unfold kinetic
  exact div_nonneg (integral_nonneg (fun x=>sq_nonneg _)) F.norm_pos.le

theorem potential_nonneg {φ:ℝ}(P:-1<cos φ)(F:Trial):0≤potential φ F:=by
  unfold potential
  exact div_nonneg (integral_nonneg (fun x=>mul_nonneg (shape_bound P x).1 (sq_nonneg _))) F.norm_pos.le

theorem potential_upper {φ:ℝ}(P:-1<cos φ)(F:Trial):potential φ F≤ peak φ:=by
  unfold potential
  apply (div_le_iff₀ F.norm_pos).2
  rw [←integral_const_mul]
  apply integral_mono (actual_potential_L1 P F) (F.norm_L1.const_mul _)
  intro x
  exact mul_le_mul_of_nonneg_right (shape_bound P x).2 (sq_nonneg _)

theorem rayleigh_lower {κ φ:ℝ}(K:0≤κ)(P:-1<cos φ)(F:Trial):
    -(κ*peak φ)≤rayleigh κ φ F:=by
  unfold rayleigh
  have E:=mul_le_mul_of_nonneg_left (potential_upper P F) K
  linarith [kinetic_nonneg F]

def groundEnergy(κ φ:ℝ):ℝ:=sInf (Set.range (rayleigh κ φ))

theorem ground_bddBelow {κ φ:ℝ}(K:0≤κ)(P:-1<cos φ):BddBelow (Set.range (rayleigh κ φ)):=by
  use -(κ*peak φ)
  rintro _ ⟨F,rfl⟩
  exact rayleigh_lower K P F

theorem ground_upper {κ φ:ℝ}(K:0≤κ)(P:-1<cos φ)(F:Trial):
    groundEnergy κ φ≤rayleigh κ φ F:=csInf_le (ground_bddBelow K P) ⟨F,rfl⟩

theorem ground_lower {κ φ:ℝ}(K:0≤κ)(P:-1<cos φ)(F:Trial):
    -(κ*peak φ)≤groundEnergy κ φ:=by
  unfold groundEnergy
  have N:(Set.range (rayleigh κ φ)).Nonempty:=⟨rayleigh κ φ F,F,rfl⟩
  apply le_csInf N
  rintro _ ⟨G,rfl⟩
  exact rayleigh_lower K P G

#print axioms rayleigh_lower
#print axioms ground_upper
#print axioms ground_lower
end AdS5CFT4.Perturbative.CuspLadder

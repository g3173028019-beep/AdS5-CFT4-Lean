import AdS5CFT4.SUSY.DolanOsborn
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Diagonal cross-ratios and the twist-two short bound
The apparent pole at x=y is removable: longitudinal analytic continuation
gives the actual Wronskian. For equal external dimensions the shorter Gauss
seed at Δ=ℓ+2 is the constant 1, not the library's generic nonpositive-c
value. This includes the spin-2 stress-tensor block and spin-1 current. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks
open Filter
open scoped Topology ENNReal

def diagonalBlock (f g : ℂ→ℂ) (x y : ℂ) :=
  x*y*(dslope f y x*g y - dslope g y x*f y)

theorem diagonal_off (f g : ℂ→ℂ) {x y:ℂ} (h:x≠y) : diagonalBlock f g x y=block f g x y := by
  rw [diagonalBlock,dslope_of_ne f h,dslope_of_ne g h,slope_def_field,slope_def_field]
  unfold block pref alternating; field_simp [sub_ne_zero.mpr h]; ring

theorem diagonal_value (f g : ℂ→ℂ) (y:ℂ) :
    diagonalBlock f g y y=y^2*(deriv f y*g y-deriv g y*f y) := by
  simp only [diagonalBlock,dslope_same,pow_two]

theorem diagonal_symmetry (f g : ℂ→ℂ) (x y:ℂ) : diagonalBlock f g x y=diagonalBlock f g y x := by
  by_cases h:x=y
  · subst y; rfl
  · rw [diagonal_off _ _ h,diagonal_off _ _ (Ne.symm h),symmetric_block]

theorem diagonal_holomorphic {f g:ℂ→ℂ} {x:ℂ} (y:ℂ) (F : AnalyticAt ℂ f x) (G : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun t ↦ diagonalBlock f g t y) x :=
  (analyticAt_id.mul analyticAt_const).mul
    (((F.dslope y).mul analyticAt_const).sub ((G.dslope y).mul analyticAt_const))

/-- The diagonal value is a genuine limit with the second cross-ratio fixed. -/
theorem wronskian_limit {f g:ℂ→ℂ} {y:ℂ} (F : DifferentiableAt ℂ f y) (G : DifferentiableAt ℂ g y) :
    Tendsto (fun x ↦ block f g x y) (𝓝[≠] y) (𝓝 (y^2*(deriv f y*g y-deriv g y*f y))) := by
  have cf:=continuousAt_dslope_same.mpr F; have cg:=continuousAt_dslope_same.mpr G
  have H : ContinuousAt (fun t ↦ diagonalBlock f g t y) y := (continuousAt_id.mul continuousAt_const).mul
    ((cf.mul continuousAt_const).sub (cg.mul continuousAt_const))
  rw [← diagonal_value]
  apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using diagonal_off _ _ hz

theorem seed_analytic (a b h : ℂ) (ok : Regular (2*h)) {x : ℂ} (X : InPatch x) :
    AnalyticAt ℂ (seed a b h) x :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (explicit_seed a b h ok X).jet.near

/-- Includes the stress tensor Δ=4,ℓ=2 in the equal-external-dimension channel. -/
def conservedBlock (ℓ : ℕ) : ℂ→ℂ→ℂ := block (seed 0 0 ((ℓ:ℂ)+1)) (fun _ ↦ 1)

theorem constant_seed (x:ℂ) : SeedAt 0 0 0 (fun _ ↦ (1:ℂ)) x := by
  have j:=Jet.const 1 x
  constructor
  · rw [j.first.deriv,j.second.deriv]; exact j
  · rw [j.first.deriv,j.second.deriv]; simp [col]

theorem conserved_C2 (ℓ : ℕ) {x y : ℂ} (ne:x≠y) (X:InPatch x) (Y:InPatch y) :
    2*halfCasimir 0 0 (conservedBlock ℓ) x y=C2 ((ℓ:ℂ)+2) ℓ*conservedBlock ℓ x y := by
  have hOK : Regular (2*((ℓ:ℂ)+1)) := by
    intro n h
    have e:=congrArg Complex.re h
    simp [Complex.add_re,Complex.mul_re] at e
    linarith [show 0≤(ℓ:ℝ) by positivity,show 0≤(n:ℝ) by positivity]
  have up : high ((ℓ:ℂ)+2) ℓ=((ℓ:ℂ)+1) := by unfold high; ring
  have low0 : weight (low ((ℓ:ℂ)+2) ℓ)=0 := by unfold low weight; ring
  apply physical_block ne
  · rw [up]; exact explicit_seed _ _ _ hOK X
  · rw [up]; exact explicit_seed _ _ _ hOK Y
  · rw [low0]; exact constant_seed x
  · rw [low0]; exact constant_seed y

theorem identity_C2 (x y : ℂ) : 2*halfCasimir 0 0 (fun _ _ ↦ 1) x y=0 := by
  simp [halfCasimir,col]

#print axioms diagonal_holomorphic
#print axioms wronskian_limit
#print axioms conserved_C2
end AdS5CFT4.SUSY.Blocks

import AdS5CFT4.Perturbative.HagedornWindingTail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # First physical thermal pole and the one-loop Hagedorn displacement

Use the actual on-shell free trace factor and independently summed D₂
thermal trace; the higher and permuted winding sums have rigorous
zero residue. The prefactor log(x)/(4π²) is the one-loop planar
pendant/necklace trace expansion (hep-th/0408178v3 (6.7)),
x=y²=exp(-β/L). The local pole displacement is first order only;
no claim of all-coupling thermal analyticity or a finite-N divergence.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Hagedorn
open Real Filter Set
open scoped Topology InnerProductSpace
open AdS5CFT4.Moduli.Letters (ZB ZF yH yH_range hagedorn_factor)
variable {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def defect (y : ℝ) := 1-ZB y-ZF y
def rootFactor (y : ℝ) := (1+y)^4*(2+sqrt 3-y)/(1-y^2)^3

theorem defect_factor {y : ℝ} (hy : 0≤y) (h : y<1) :
    defect y=rootFactor y*(yH-y) := by
  unfold defect rootFactor
  rw [hagedorn_factor hy h]
  ring

theorem rootFactor_pos {y : ℝ} (hy : 0≤y) (h : y<1) : 0<rootFactor y := by
  unfold rootFactor
  have A : 0<2+sqrt 3-y := by linarith [sqrt_nonneg 3]
  have B : 0<1-y^2 := sub_pos.mpr (pow_lt_one₀ hy h (by decide))
  positivity

theorem factor_at_root : rootFactor yH*yH=3 := by
  have R := yH_range
  have J : 2+sqrt 3-yH=4-2*yH := by unfold yH;ring
  unfold rootFactor
  rw [J,show 1-yH^2=(1-yH)*(1+yH) by ring]
  field_simp [(sub_pos.mpr R.2).ne',show 1+yH≠0 by positivity [R.1]]
  linear_combination (yH-3)*root_equation

def simplePoleResidue (y : ℝ) :=
  (Real.log (y^2)/(4*π^2))*closedTrace y/rootFactor y

theorem simplePole_continuous : ContinuousAt simplePoleResidue yH := by
  have R := yH_range
  have H : 1-yH≠0 := (sub_pos.mpr R.2).ne'
  have H2 : 1-yH^2≠0 := (sub_pos.mpr (pow_lt_one₀ R.1.le R.2 (by decide))).ne'
  have Y : yH^2≠0 := pow_ne_zero _ R.1.ne'
  have F : rootFactor yH≠0 := (rootFactor_pos R.1.le R.2).ne'
  unfold simplePoleResidue closedTrace rootFactor
  unfold rootFactor at F
  fun_prop (disch:=first | assumption | positivity)

def poleCoefficient (y : ℝ) :=
  Real.log (y^2)/(4*π^2)*physicalTrace y/defect y

theorem actual_first_pole :
    Tendsto (fun y:ℝ=>(yH-y)*poleCoefficient y) (𝓝[<] yH)
      (𝓝 (simplePoleResidue yH)) := by
  have N : Set.Ioo (0:ℝ) yH∈𝓝[<] yH := by
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds yH_range.1)) self_mem_nhdsWithin
  apply simplePole_continuous.continuousWithinAt.congr'
  filter_upwards [N] with y hy
  have h : y<1 := hy.2.trans yH_range.2
  have E := defect_factor hy.1.le h
  unfold poleCoefficient simplePoleResidue
  rw [E,trace_eq hy.1.le h]
  field_simp [(sub_pos.mpr hy.2).ne',(rootFactor_pos hy.1.le h).ne'] <;> ring

def firstShift : ℝ := -simplePoleResidue yH
theorem actual_shift_y : firstShift= -yH*Real.log (yH^2)/(16*π^2) := by
  have H := factor_at_root
  have F := (rootFactor_pos yH_range.1.le yH_range.2).ne'
  have E : closedTrace yH=3/4 := (trace_eq yH_range.1.le yH_range.2).symm.trans actual_D2_at_H
  unfold firstShift simplePoleResidue
  rw [E]
  have K : rootFactor yH=3/yH := (eq_div_iff yH_range.1.ne').mpr H
  rw [K]
  field_simp [pi_ne_zero,yH_range.1.ne'] <;> ring

def logTemperature (y : ℝ) := -Real.log (-2*Real.log y)

theorem logTemperature_deriv {y : ℝ} (hy : 0<y) (h : y<1) :
    HasDerivAt logTemperature (-1/(y*Real.log y)) y := by
  have L : Real.log y<0 := Real.log_neg hy h
  have D := ((Real.hasDerivAt_log hy.ne').const_mul (-2)).log (by linarith : -2*Real.log y≠0)
  convert D.neg using 1
  · funext s
    rfl
  · field_simp [hy.ne',L.ne'] <;> ring

/-- First-order displacement read from the actual thermal pole, and the
logarithm of the corresponding temperature (unit S³ radius). -/
theorem actual_temperature_shift :
    HasDerivAt (fun ε:ℝ=>logTemperature (yH+ε*firstShift)) (1/(8*π^2)) 0 := by
  have R := yH_range
  let f (ε : ℝ) := yH+ε*firstShift
  have A : HasDerivAt f firstShift 0 := by
    simpa only [f,id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const firstShift).const_add yH)
  have D : HasDerivAt logTemperature (-1/(yH*Real.log yH)) (f 0) := by
    have E : f 0=yH := by simp [f]
    rw [E]
    exact logTemperature_deriv R.1 R.2
  have E : (-1/(yH*Real.log yH))*firstShift=1/(8*π^2) := by
    rw [actual_shift_y,Real.log_pow]
    field_simp [pi_ne_zero,R.1.ne',(Real.log_neg R.1 R.2).ne] <;> ring
  change HasDerivAt (logTemperature ∘ f) _ 0
  rw [←E]
  exact D.comp 0 A

/-- The actual entire Eq.(6.7) interaction bracket has the same residue
as its first simple-trace winding, by the two rigorously controlled tails. -/
def fullBracket (S : ThermalInput α V) (y : ℝ) : ℂ :=
  (Real.log (y^2)/(4*π^2):ℝ)*
    ((signedTrace S y 0)/((defect y):ℂ)+higherSum S y+PDsum S y)

theorem actual_full_residue (S : ThermalInput α V) :
    Tendsto (fun y:ℝ=>((yH-y):ℂ)*fullBracket S y) (𝓝[<] yH)
      (𝓝 (simplePoleResidue yH:ℂ)) := by
  have U := Complex.continuous_ofReal.continuousAt.tendsto.comp actual_first_pole
  have R := ((higher_no_extra_pole S).add (PD_no_extra_pole S)).mono_left (nhdsWithin_le_nhds (s:=Iio yH))
  have L : Tendsto (fun y:ℝ=>(Real.log (y^2)/(4*π^2):ℂ)) (𝓝[<] yH)
      (𝓝 (Real.log (yH^2)/(4*π^2):ℂ)) := by
    have C : ContinuousAt (fun y:ℝ=>Real.log (y^2)/(4*π^2)) yH := by
      have E : yH^2≠0 := pow_ne_zero _ yH_range.1.ne'
      fun_prop (disch:=first | assumption | positivity)
    have EqF : (Complex.ofReal ∘ fun y:ℝ=>Real.log (y^2)/(4*π^2))=
        (fun y:ℝ=>(Real.log (y^2):ℂ)/(4*(π:ℂ)^2)) := by
      funext y
      simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    have K := Complex.continuous_ofReal.continuousAt.tendsto.comp (C.continuousWithinAt (s:=Iio yH))
    rw [EqF] at K
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat] using K
  have T := U.add (L.mul R)
  simp only [mul_zero,add_zero] at T
  apply T.congr'
  have N : Set.Ioo (0:ℝ) yH∈𝓝[<] yH :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds yH_range.1)) self_mem_nhdsWithin
  filter_upwards [N] with y hy
  have h : y<1 := hy.2.trans yH_range.2
  simp only [Function.comp_apply]
  unfold fullBracket poleCoefficient
  rw [first_winding S hy.1.le h]
  push_cast
  ring

#print axioms actual_first_pole
#print axioms actual_temperature_shift
#print axioms actual_full_residue
end AdS5CFT4.Perturbative.Hagedorn

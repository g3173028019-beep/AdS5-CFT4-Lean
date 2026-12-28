import AdS5CFT4.Moduli.D3ExtremalThroat
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A minimally coupled test scalar on the *derived* extremal throat.
Zero temporal frequency does not mean zero covariant time derivative.
We retain the actual scalar divergence, 3d spatial wave and R connection.
The BF criterion below concerns real static *IR indices*, not a proof of
a normalizable UV mode, global instability, or the IIB Kaluza–Klein spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Matrix Filter Set
open scoped BigOperators Topology

def irGram (L H z : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![-ellSq L/z^2,ellSq L/z^2,(H/L)^2,(H/L)^2,(H/L)^2]
def irMeasure (L H z : ℝ) := Real.sqrt (-(irGram L H z).det)

theorem throat_measure {L H z : ℝ} (hL : 0<L) (hH : 0<H) (hz : 0<z) :
    irMeasure L H z=(ellSq L/z^2)*(H/L)^3 := by
  have h : -(irGram L H z).det=((ellSq L/z^2)*(H/L)^3)^2 := by
    simp [irGram,det_diagonal,Fin.prod_univ_succ]; ring
  rw [irMeasure,h,Real.sqrt_sq (by unfold ellSq; positivity)]

def covTime (q A : ℝ) (f : ℝ→ℂ) (t : ℝ) := deriv f t-Complex.I*(q*A:ℝ)*f t

theorem charged_static (q A t : ℝ) : covTime q A (covTime q A (fun _ ↦ 1)) t = -((q*A)^2:ℝ) := by
  have h : covTime q A (fun _ ↦ (1:ℂ))=fun _ ↦ -Complex.I*(q*A:ℝ) := by
    funext s; simp [covTime]
  rw [h]
  simp [covTime]
  linear_combination (norm := ring_nf) ((q:ℂ)*A)^2*Complex.I_sq

def momentum2 (k : Fin 3→ℝ) := ∑ i,k i^2
def spatialWave (k x : Fin 3→ℝ) := Real.cos (∑i,k i*x i)
def translatedWave (k x : Fin 3→ℝ) (i : Fin 3) (t : ℝ) :=
  Real.cos (∑j,k j*(x j + if j=i then t else 0))
def spatialLap (k x : Fin 3→ℝ) := ∑ i, deriv (deriv (translatedWave k x i)) 0

theorem actual_spatial_wave (k x : Fin 3→ℝ) :
    spatialLap k x= -momentum2 k*spatialWave k x := by
  let θ := ∑i,k i*x i
  have ht (i : Fin 3) : translatedWave k x i=(fun t ↦ Real.cos (θ+k i*t)) := by
    funext t
    simp [translatedWave,θ,mul_add,Finset.sum_add_distrib,mul_ite]
  have d (i : Fin 3) : deriv (translatedWave k x i) = fun t ↦ -Real.sin (θ+k i*t)*k i := by
    funext t; rw [ht]
    exact (((hasDerivAt_id t).const_mul (k i)).const_add θ).cos.deriv.trans (by simp)
  have dd (i : Fin 3) : deriv (deriv (translatedWave k x i)) 0 = -k i^2*Real.cos θ := by
    rw [d]
    convert (((((hasDerivAt_id (0:ℝ)).const_mul (k i)).const_add θ).sin.neg).mul_const (k i)).deriv using 1
    <;> simp <;> ring
  simp [spatialLap,dd,momentum2,spatialWave,θ,Finset.sum_mul]

def radialDiv (L H : ℝ) (u : ℝ→ℝ) (z : ℝ) :=
  deriv (fun w ↦ irMeasure L H w*(w^2/ellSq L)*deriv u w) z/irMeasure L H z

theorem contracted_radial {L H z : ℝ} (hL : 0<L) (hH : 0<H) (hz : 0<z) (u : ℝ→ℝ)
    (d : DifferentiableAt ℝ (deriv u) z) : radialDiv L H u z =
      z^2/ellSq L*deriv (deriv u) z := by
  have eq : (fun w ↦ irMeasure L H w*(w^2/ellSq L)*deriv u w) =ᶠ[𝓝 z]
      (fun w ↦ (H/L)^3*deriv u w) := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    rw [throat_measure hL hH hw]
    unfold ellSq
    field_simp <;> ring
  have dk : deriv (fun w ↦ (H/L)^3*deriv u w) z=(H/L)^3*deriv (deriv u) z :=
    (d.hasDerivAt.const_mul _).deriv
  rw [radialDiv,eq.deriv_eq,dk,throat_measure hL hH hz]
  unfold ellSq; field_simp <;> ring

/-- Static separated divergence of the five-dimensional wave operator,
not just its indicial polynomial. q is measured in the A_R=A/L convention. -/
def irKG (L H a q M2 : ℝ) (k x : Fin 3→ℝ) (u : ℝ→ℝ) (z : ℝ) : ℂ :=
  (-z^2/ellSq L:ℝ)*covTime q (eIR L H a/z) (covTime q (eIR L H a/z) (fun _ ↦ 1)) 0*
      (u z:ℂ)*spatialWave k x + radialDiv L H u z*spatialWave k x +
    (L/H)^2*spatialLap k x*u z - M2*u z*spatialWave k x

def effectiveM2 (L H M2 : ℝ) (k : Fin 3→ℝ) := M2+(L/H)^2*momentum2 k

theorem irKG_static {L H z : ℝ} (hL : 0<L) (hH : 0<H) (hz : 0<z)
    (a q M2 : ℝ) (k x : Fin 3→ℝ) (u : ℝ→ℝ) (d : DifferentiableAt ℝ (deriv u) z) :
    irKG L H a q M2 k x u z=
      (((z^2*deriv (deriv u) z+((q*eIR L H a)^2-ellSq L*effectiveM2 L H M2 k)*u z)*
        spatialWave k x/ellSq L:ℝ):ℂ) := by
  rw [irKG,charged_static,actual_spatial_wave,contracted_radial hL hH hz u d]
  unfold effectiveM2
  push_cast
  have he : (ellSq L:ℂ)≠0 := by exact_mod_cast (show ellSq L≠0 by unfold ellSq; positivity)
  have hzc : (z:ℂ)≠0 := by exact_mod_cast hz.ne'
  field_simp [hzc,he]
  <;> ring

#print axioms actual_spatial_wave
#print axioms irKG_static
end AdS5CFT4.Moduli.Charge

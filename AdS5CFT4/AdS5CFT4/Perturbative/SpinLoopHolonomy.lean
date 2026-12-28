import AdS5CFT4.Perturbative.HopfSpinString
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Global obstruction to closed horizontal fast-string data

Starting with any normalized periodic spinor representative, integrate its
actual Hopf connection to construct the horizontal representative. It closes
exactly when the integrated Berry connection is a multiple of 2π. This makes
the global spatial-level restriction explicit instead of imposing horizontal
closure without an existence criterion.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Complex Real
open scoped ComplexConjugate Interval
set_option linter.unusedSimpArgs false

def ph (θ : ℝ) := Complex.exp ((θ:ℂ)*I)
def turn (θ : ℝ) (u : Spinor) : Spinor := fun b=>ph θ*u b
def turnV (θ a : ℝ) (u v : Spinor) : Spinor := fun b=>ph θ*((a:ℂ)*I*u b+v b)
def connection (u v : ℝ→Spinor) (x : ℝ) := (sip (u x) (v x)).im
def correctedAngle (u v : ℝ→Spinor) (x : ℝ) := -(∫ t in 0..x,connection u v t)

theorem ph_unit (θ : ℝ) : conj (ph θ)*ph θ=1 := by
  simp only [ph,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  rw [show (θ:ℂ)*(-I)+θ*I=0 by ring,Complex.exp_zero]
theorem phase_norm (θ : ℝ) : normSq (ph θ)=1 := by
  have e:=congrArg Complex.re (ph_unit θ)
  simpa [Complex.mul_re,Complex.normSq_apply] using e

theorem turn_invariant (θ : ℝ) (u : Spinor) :
    mag (turn θ u)=mag u ∧ bloch (turn θ u)=bloch u := by
  have e (z w : ℂ) : conj (ph θ*z)*(ph θ*w)=conj z*w := by
    rw [map_mul];calc
      _ = (conj (ph θ)*ph θ)*(conj z*w) := by ring
      _ = _ := by rw [ph_unit,one_mul]
  dsimp only [turn,mag,bloch]
  rw [e]
  simp [map_mul,phase_norm]

theorem differentiated_turnV {u : ℝ→Spinor} {v : Spinor} {θ : ℝ→ℝ} {a x : ℝ}
    (dθ : HasDerivAt θ a x) (du : ∀ b,HasDerivAt (fun s=>u s b) (v b) x) (b : Bool) :
    HasDerivAt (fun s=>turn (θ s) (u s) b) (turnV (θ x) a (u x) v b) x := by
  have g : HasDerivAt (fun t=>(θ t:ℂ)) (a:ℂ) x:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x dθ
  have P:=((g.mul_const I).cexp).mul (du b)
  convert P using 1 <;> first | rfl | (unfold turnV ph;ring)

theorem connection_transform (θ a : ℝ) (u v : Spinor) :
    (sip (turn θ u) (turnV θ a u v)).im=a*mag u+(sip u v).im := by
  have each (b : Bool) : conj (turn θ u b)*turnV θ a u v b=
      (a:ℂ)*I*(conj (u b)*u b)+conj (u b)*v b := by
    dsimp [turn,turnV]
    rw [map_mul]
    calc
      _ = (conj (ph θ)*ph θ)*((a:ℂ)*I*(conj (u b)*u b)+conj (u b)*v b) := by ring
      _ = _ := by rw [ph_unit,one_mul]
  simp only [sip,Fintype.sum_bool,each,Complex.add_im]
  simp [mag,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring

theorem horizontal_rep (u v : ℝ→Spinor) (hu : ∀ x,mag (u x)=1) (c : Continuous (connection u v))
    (D : ∀ x b,HasDerivAt (fun t=>u t b) (v x b) x) (x : ℝ) :
    let θ:=correctedAngle u v x
    let a:= -connection u v x
    (∀ b,HasDerivAt (fun t=>turn (correctedAngle u v t) (u t) b) (turnV θ a (u x) (v x) b) x) ∧
    (sip (turn θ (u x)) (turnV θ a (u x) (v x))).im=0 := by
  dsimp only
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine ⟨fun b=>differentiated_turnV d.neg (D x) b,?_⟩
  simp [connection_transform,connection,hu]

theorem phase_one_iff (θ : ℝ) : ph θ=1 ↔ ∃ m : ℤ,θ=(m:ℝ)*(2*π) := by
  rw [ph,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m,e⟩
    refine ⟨m,?_⟩
    have t:=congrArg Complex.im e
    simpa [Complex.mul_im,Complex.mul_re] using t
  · rintro ⟨m,rfl⟩
    exact ⟨m,by push_cast;ring⟩

theorem closes_iff (u v : ℝ→Spinor) (unit : mag (u 0)=1) (closed : u 1=u 0) :
    turn (correctedAngle u v 1) (u 1)=turn (correctedAngle u v 0) (u 0) ↔
    ∃ m : ℤ,(∫ x in 0..1,connection u v x)=(m:ℝ)*(2*π) := by
  have nz : ∃ b,u 0 b≠0 := by
    by_contra! H; simp [mag,H] at unit
  obtain ⟨b,hb⟩:=nz
  have z : ph (correctedAngle u v 0)=1 := by simp [correctedAngle,ph]
  rw [closed]
  constructor
  · intro H
    have e:=congrFun H b
    change ph (correctedAngle u v 1)*u 0 b=ph (correctedAngle u v 0)*u 0 b at e
    rw [z] at e
    have p:=mul_right_cancel₀ hb e
    obtain ⟨m,h⟩:=(phase_one_iff _).1 p
    exact ⟨-m,by unfold correctedAngle at h;push_cast;linarith⟩
  · rintro ⟨m,h⟩
    have p:ph (correctedAngle u v 1)=1 := (phase_one_iff _).2 ⟨-m,by simp [correctedAngle,h]⟩
    funext b;simp [turn,z,p]

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.horizontal_rep
#print axioms AdS5CFT4.Perturbative.LongWave.closes_iff

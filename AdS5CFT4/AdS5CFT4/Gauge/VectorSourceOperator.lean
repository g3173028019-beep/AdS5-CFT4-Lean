import AdS5CFT4.Gauge.VectorShearBoundary
import Mathlib.Analysis.Analytic.Constructions

/-! # Linear resolvent behind the two-endpoint Einstein vector problem

The same actual radial integral operators are bounded real-linear maps on
C([0,1]). This permits taking frequency derivatives of the full sourced
resolvent, rather than identifying a Green pole from a zero of the
sourceless eigenvalue equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Set Filter MeasureTheory VectorShear
open ShearVolterra (Seg clip)
open scoped Topology

private theorem scalR (n : ℕ) (a : ℝ) (W : S) : R n (a•W)=a•R n W := by
  ext x
  change (∫ t in (0:ℝ)..1,(right x (clip t):ℝ)^n*(a*W (right x (clip t))))=
    a*(∫ t in (0:ℝ)..1,(right x (clip t):ℝ)^n*W (right x (clip t)))
  simp_rw [mul_left_comm _ a,intervalIntegral.integral_const_mul]
private theorem scalA (a : ℝ) (W : S) : A (a•W)=a•A W := by
  ext x
  change (∫ t in (0:ℝ)..1,(clip t:ℝ)^3*(a*W (left x (clip t))))=
    a*(∫ t in (0:ℝ)..1,(clip t:ℝ)^3*W (left x (clip t)))
  simp_rw [mul_left_comm _ a,intervalIntegral.integral_const_mul]
private theorem scalCore (a : ℝ) (B C : S) : core (a•B) (a•C)=a•core B C := by
  ext x; simp [core,scalR,scalA];ring

def toCL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E→F) (sub : ∀x y,f (x-y)=f x-f y) (scal : ∀ a : ℝ,∀x,f (a•x)=a•f x)
    (K : ℝ) (bound : ∀x,‖f x‖≤K*‖x‖) : E→L[ℝ] F :=
  LinearMap.mkContinuous (⟨⟨f,fun x y=> by
    have := sub (x+y) y; rw [add_sub_cancel_right] at this; exact (eq_sub_iff_add_eq.mp this).symm⟩,scal⟩ : E→ₗ[ℝ] F) K bound

def T : S→L[ℝ] S := toCL (fun W=>Q W-1)
  (fun X Y=>by
    ext x; change (1-(1-(x:ℝ))*R 0 (X-Y) x)-1=((1-(1-(x:ℝ))*R 0 X x)-1)-((1-(1-(x:ℝ))*R 0 Y x)-1)
    rw [R_sub];change (1-(1-(x:ℝ))*(R 0 X x-R 0 Y x))-1=_;ring)
  (fun a X=>by
    ext x;change (1-(1-(x:ℝ))*R 0 (a•X) x)-1=a*((1-(1-(x:ℝ))*R 0 X x)-1)
    rw [scalR];change (1-(1-(x:ℝ))*(a*R 0 X x))-1=_;ring) 1
  (fun X=>by simpa only [one_mul] using Q_one_diff X)

def Kone : S→L[ℝ] S := toCL (fun W=>core W 0)
  (fun X Y=> by simpa using (core_difference X 0 Y 0).symm)
  (fun a X=>by simpa using scalCore a X 0) 1
  (fun X=>by simpa using core_estimate X 0)
def Ktwo : S→L[ℝ] S := toCL (fun W=>core 0 W)
  (fun X Y=>by simpa using (core_difference 0 X 0 Y).symm)
  (fun a X=>by simpa using scalCore a 0 X) 4
  (fun X=>by simpa using core_estimate 0 X)
def mass : S→L[ℝ] ℝ := toCL (fun W=>M 3 W) (M_sub 3)
  (fun a X=>congrArg (fun Z : S=>Z zero) (scalR 3 a X)) 1
  (fun X=>by simpa only [one_mul,Real.norm_eq_abs] using Mbound 3 X)

theorem core_decomp (X Y : S) : core X Y=Kone X+Ktwo Y := by
  have c := core_difference X Y X 0
  change core X Y=core X 0+core 0 Y
  simp only [sub_self,sub_zero] at c; rw [sub_eq_iff_eq_add] at c; rw [c,add_comm]

def Uop : S→L[ℝ] S := Kone+Ktwo
def Vop : S→L[ℝ] S := Ktwo.comp T
def LOp (l p : ℝ) : S→L[ℝ] S := l•Uop+p•Vop

def coulomb (l p : ℝ) : S→L[ℝ] S := Ring.inverse (1-LOp l p)

def inverseGood (l p : ℝ) := ‖LOp l p‖<1

theorem coulomb_exact {l p : ℝ} (good : inverseGood l p) (Y : S) : coulomb l p Y - LOp l p (coulomb l p Y)=Y := by
  have h := (Units.oneSub (LOp l p) good).mul_inv
  have he : ((1-LOp l p)*coulomb l p : S→L[ℝ] S)=1 := by
    rw [coulomb,NormedRing.inverse_one_sub (LOp l p) good];exact h
  exact congrArg (fun Z : S→L[ℝ] S=>Z Y) he

#print axioms coulomb_exact
end AdS5CFT4.Gauge.VectorSource

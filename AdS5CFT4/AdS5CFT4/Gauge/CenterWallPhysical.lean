import AdS5CFT4.Gauge.CenterWallColor
import AdS5CFT4.Gauge.CenterWallDeterminant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The actual Euclidean color and circle normalizations.
Bosonic periodic/fermionic antiperiodic modes have eta=0,1/2.
The physical 8+8 transverse/ghost-reduced Gaussian multiplicities
are the perturbative Hessian input, independent of the computations. -/
noncomputable section
namespace AdS5CFT4.Gauge.CenterWall
open Real Set MeasureTheory Matrix

def A0 (k l:ℕ) (T q:ℝ) : Matrix (Color k l) (Color k l) ℝ :=
  (2*π*T*q) • Y k l

theorem kinetic_trace {k l:ℕ} (h:0<k+l) (T v:ℝ) :
    Matrix.trace (A0 k l T v * A0 k l T v) =
      (2*π*T*v)^2*(k:ℝ)*l/(k+l:ℕ) := by
  unfold A0
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,square_trace h]
  simp
  ring

def kinetic (T lam:ℝ) (k l:ℕ) : ℝ := 4*π^2*T*k*l/lam

def potential (T:ℝ) (k l:ℕ) : ℝ := 16*π^2*T^3*k*l/3

theorem true_gradient {T g2 lam:ℝ} (hT:0<T) (hg:0<g2)
    {k l:ℕ} (h:0<k+l) (hlam:lam=g2*(k+l:ℕ)) (v:ℝ) :
    Matrix.trace (A0 k l T v * A0 k l T v)/(g2*T) = kinetic T lam k l*v^2 := by
  rw [kinetic_trace h,kinetic,hlam]
  have N:((k+l:ℕ):ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt h)
  field_simp
  ring

def timeMode (T η:ℝ) (n:ℤ) (t:ℝ) : ℂ :=
  Complex.exp (((2*π*T*(n+η)*t:ℝ):ℂ)*Complex.I)

theorem actual_time_deriv (T η:ℝ) (n:ℤ) (t:ℝ) :
    HasDerivAt (timeMode T η n) (((2*π*T*(n+η):ℝ):ℂ)*Complex.I*timeMode T η n t) t := by
  have h:=((hasDerivAt_id t).const_mul (2*π*T*(n+η))).ofReal_comp.mul_const Complex.I
  apply h.cexp.congr_deriv
  simp [timeMode,id]
  ring

/-- Actual D_0 coefficient of a color eigenmode. Its adjoint multiplier
is exactly the commutator eigenvalue of actual_commutator. -/
theorem shifted_frequency {k l:ℕ} (a b:Color k l) (T η q:ℝ) (n:ℤ) (t:ℝ) :
    deriv (timeMode T η n) t +
    ((2*π*T*q*charge a b:ℝ):ℂ)*Complex.I*timeMode T η n t =
    ((2*π*T*(n+η+q*charge a b):ℝ):ℂ)*Complex.I*timeMode T η n t := by
  rw [(actual_time_deriv T η n t).deriv]
  push_cast
  ring

/-- Integration over the actual thermal momentum modes and over the
Euclidean time circle of length β=1/T. There are eight bosonic and
eight fermionic physical oscillator species, and 2kl charged colors.
The three-dimensional radial measure is p²/(2π²). -/
theorem physical_potential {T q:ℝ} (hT:0<T) (hq:q∈Icc (0:ℝ) 1)
    (k l:ℕ) :
    8*(2*(k:ℝ)*l)/(2*π^2)*
       (∫p in Ioi (0:ℝ),p^2*relativeLog (exp (-(p/T))) q)
       = potential T k l*profile q:=by
  rw [true_log_integral hT hq,potential]
  field_simp
  ring

#print axioms true_gradient
#print axioms shifted_frequency
#print axioms physical_potential
end AdS5CFT4.Gauge.CenterWall

import AdS5CFT4.Perturbative.BetaPlanarBonds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-! # Actual single-impurity cyclic trace at real beta

Two different-flavor neighbor bonds survive; by trace cyclicity both
hops give precisely the same polynomial as the input. At length ≥3 the
leading planar one-loop F-term result is 4 sin²(πβ) in λ/(8π²) units.
Do not apply the unprojected formula to the length-two SU(N) prewrapping
problem.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Beta
open MvPolynomial
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scan_run (q : ℂ) (u : Word) (n : ℕ) (x : Bool) (v : Word) :
    (scan q u (List.replicate (n+1) x ++ v) : Pol ι ℂ) =
      scan q (u++List.replicate n x) (x::v) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    change scan q u (x::(List.replicate (n+1) x++v))=_
    rw [scan]
    have h : (localDensity q x ((List.replicate (n+1) x++v)++u) : Pol ι ℂ)=0 := by
      simp [List.replicate_succ,localDensity]
    rw [h,zero_add,ih]
    simp [List.replicate_succ,List.append_assoc]

def impurityWord (n : ℕ) : Word := true::List.replicate (n+2) false

theorem actual_cyclic_one (q : ℂ) (n : ℕ) :
    (scan q [] (impurityWord n) : Pol ι ℂ)=
      (2-C q-C (conj q))*obs (impurityWord n) := by
  unfold impurityWord
  rw [scan]
  have h := scan_run (ι:=ι) q [true] (n+1) false []
  simp only [List.append_nil] at h
  simp only [List.nil_append,List.append_nil] 
  rw [h,scan,scan]
  change (obs (true::false::List.replicate (n+1) false) : Pol ι ℂ) -
      C (conj q)*obs (false::true::List.replicate (n+1) false) +
      (obs (false::true::List.replicate (n+1) false) -
        C q*obs (true::false::List.replicate (n+1) false)+0) = _
  have app (k : ℕ) : List.replicate k false++[false]=List.replicate (k+1) false := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ,List.cons_append,ih]
  have E : (obs (false::true::List.replicate (n+1) false) : Pol ι ℂ)=
      obs (true::List.replicate (n+2) false) := by
    calc
      _ = obs (true::(List.replicate (n+1) false++[false])) := obs_rotate [false] (true::List.replicate (n+1) false)
      _ = _ := by rw [app]
  rw [E]
  change (obs (true::List.replicate (n+2) false) : Pol ι ℂ) -
    C (conj q)*obs (true::List.replicate (n+2) false)+
    (obs (true::List.replicate (n+2) false) - C q*obs (true::List.replicate (n+2) false)+0)=_
  ring

def realBeta (β : ℝ) : ℂ := Complex.exp (-(2*Real.pi*β:ℝ)*Complex.I)

theorem real_beta_unit (β : ℝ) : conj (realBeta β)*realBeta β=1 := by
  rw [realBeta,←Complex.exp_conj,←Complex.exp_add]
  have h : conj (-(2*Real.pi*β:ℝ)*Complex.I)+(-(2*Real.pi*β:ℝ)*Complex.I)=0 := by
    rw [map_mul,Complex.conj_I,map_neg,Complex.conj_ofReal]
    ring
  rw [h,Complex.exp_zero]

theorem real_beta_energy (β : ℝ) :
    2-realBeta β-conj (realBeta β)=(4*Real.sin (Real.pi*β)^2:ℝ) := by
  rw [realBeta,←Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
  rw [Complex.exp_mul_I,show (-(2*Real.pi*β:ℝ):ℂ)*(-Complex.I)=(2*Real.pi*β:ℝ)*Complex.I by push_cast;ring,Complex.exp_mul_I]
  simp only [Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have hh:=Real.cos_two_mul (Real.pi*β)
  have hc:=Real.sin_sq_add_cos_sq (Real.pi*β)
  have h : Real.cos (2*Real.pi*β)=1-2*Real.sin (Real.pi*β)^2 := by rw [show 2*Real.pi*β=2*(Real.pi*β) by ring,hh];nlinarith
  rw [h]
  push_cast
  ring

/-- The actual trace D₂'s leading color coefficient, normalized separately
by λ/(8π²). The nonempty-cut contribution is explicitly retained. -/
theorem actual_real_beta_planar (β : ℝ) (n : ℕ) :
    vertex (realBeta β) (obs (impurityWord n) : Pol ι ℂ)=
      (Fintype.card ι : Pol ι ℂ)*C ((4*Real.sin (Real.pi*β)^2:ℝ):ℂ)*obs (impurityWord n)+
      remainder (realBeta β) (impurityWord n) := by
  rw [actual_planar_phase _ (real_beta_unit β),actual_cyclic_one]
  rw [show (2-C (realBeta β)-C (conj (realBeta β)) : Pol ι ℂ)=C (2-realBeta β-conj (realBeta β)) by
        simp only [map_sub]
        rw [show (C (2:ℂ) : Pol ι ℂ)=2 from map_natCast (C : ℂ →+* Pol ι ℂ) 2],
      real_beta_energy]
  ring

#print axioms actual_cyclic_one
#print axioms real_beta_energy
#print axioms actual_real_beta_planar
end AdS5CFT4.Perturbative.Beta

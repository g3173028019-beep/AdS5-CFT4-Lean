import AdS5CFT4.Perturbative.BetaFtermVertex
import AdS5CFT4.Perturbative.PlanarReduction
/-! # Actual empty color loops give the phase-twisted local permutation
Keep both oriented cut coefficients and all nonempty trace factors.
The q-phase is read from the original F matrix; the adjoint supplies
the opposite phase. This is not an ansatz for a deformed spin chain.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Beta
open Matrix MvPolynomial Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSimpArgs false

def out (q : ℂ) (w : Word) : Pol ι ℂ :=
  obs (false::true::w)-C q*obs (true::false::w)

theorem trace_out (q : ℂ) (w : Word) :
    (field (ι:=ι) q * word w).trace=out q w := by
  simp [field,out,obs,word,sub_mul,Matrix.trace_sub,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]

def cutChannel (q : ℂ) (f g : Bool) (w : Word) (weight : Word → Pol ι ℂ) : Pol ι ℂ :=
  ((cuts f w).map fun c =>
    ((cuts g (c.2++c.1)).map fun d => weight d.1*out q d.2).sum).sum

theorem channel_trace (q : ℂ) (f g : Bool) (w : Word) :
    (field (ι:=ι) q * orderedCuts f g w).trace=cutChannel q f g w obs := by
  simp only [orderedCuts,tr_left_list,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    trace_out,cutChannel]

def orientedHead (q : ℂ) (g : Bool) : Word → Pol ι ℂ
  | [] => 0
  | a::v => if a=g then out q v else 0

def bonds (q : ℂ) (f g : Bool) (u v : Word) : Pol ι ℂ :=
  ((cuts f v).map fun c => orientedHead q g (c.2++(u++c.1))).sum

private theorem empty_cut (q : ℂ) (g : Bool) (w : Word) :
    ((cuts g w).map fun d =>
      (if d.1=[] then (out q d.2 : Pol ι ℂ) else 0)).sum = orientedHead q g w := by
  cases w with
  | nil => simp [cuts,orientedHead]
  | cons x v =>
    have h (l : List Cut) :
        ((l.map fun d : Cut => (x::d.1,d.2)).map
          fun d : Cut => if d.1=[] then (out q d.2 : Pol ι ℂ) else 0).sum = 0 := by
      induction l with
      | nil => simp
      | cons d l ih => simp [-List.map_map,ih]
    by_cases hx : x=g
    · subst x; simp [-List.map_map,cuts,orientedHead,List.sum_append,h]
    · simp [-List.map_map,cuts,orientedHead,hx,List.sum_append,h]

private theorem channel_split (q : ℂ) (f g : Bool) (w : Word) :
    cutChannel q f g w (obs : Word → Pol ι ℂ) =
      (Fintype.card ι : Pol ι ℂ)*bonds q f g [] w+
      cutChannel q f g w nonemptyTrace := by
  have H (v : Word) :
      ((cuts g v).map fun d => (obs d.1 : Pol ι ℂ)*out q d.2).sum =
        (Fintype.card ι : Pol ι ℂ)*orientedHead q g v +
        ((cuts g v).map fun d => (nonemptyTrace d.1 : Pol ι ℂ)*out q d.2).sum := by
    rw [←empty_cut,←List.sum_map_mul_left,←List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d _
    by_cases h : d.1=[] <;> simp [h,obs,word,nonemptyTrace]
  simp only [cutChannel,H,List.sum_map_add,List.sum_map_mul_left,bonds,List.nil_append]

def localDensity (q : ℂ) (x : Bool) : Word → Pol ι ℂ
  | [] => 0
  | y::v => if x=y then 0 else
      obs (x::y::v)-C (if x then conj q else q)*obs (y::x::v)

def scan (q : ℂ) (u : Word) : Word → Pol ι ℂ
  | [] => 0
  | x::v => localDensity q x (v++u)+scan q (u++[x]) v

private theorem scan_step (q : ℂ) (f g x : Bool) (u v : Word) :
    (bonds q f g u (x::v) : Pol ι ℂ) =
      (if x=f then orientedHead q g (v++u) else 0)+bonds q f g (u++[x]) v := by
  by_cases h : x=f <;> simp [bonds,cuts,h,List.sum_append,Function.comp_def,List.append_assoc]

theorem local_phase (q : ℂ) (hq : conj q*q=1) (x : Bool) (w : Word) :
    ((if x=false then orientedHead q true w else 0) -
      C (conj q)*(if x=true then orientedHead q false w else 0) : Pol ι ℂ) =
      localDensity q x w := by
  have H : (C (conj q) : Pol ι ℂ)*C q=1 := by rw [←map_mul,hq,map_one]
  cases x <;> cases w with
  | nil => simp [orientedHead,localDensity]
  | cons y v =>
    cases y <;> simp [orientedHead,localDensity,out,mul_sub,←mul_assoc,H] <;> ring

theorem bonds_scan (q : ℂ) (hq : conj q*q=1) (u v : Word) :
    (bonds q false true u v : Pol ι ℂ)-
      C (conj q)*bonds q true false u v=scan q u v := by
  induction v generalizing u with
  | nil => simp [bonds,cuts,scan]
  | cons x v ih =>
    rw [scan_step,scan_step,scan,←ih,←local_phase q hq]
    ring

def remainder (q : ℂ) (w : Word) : Pol ι ℂ :=
  cutChannel q false true w nonemptyTrace-
    C (conj q)*cutChannel q true false w nonemptyTrace

/-- Arbitrary cyclic trace length; each empty prefix is exactly N
and every other cut retains its actual color trace. -/
theorem actual_planar_phase (q : ℂ) (hq : conj q*q=1) (w : Word) :
    vertex q (obs w : Pol ι ℂ)=(Fintype.card ι : Pol ι ℂ)*scan q [] w+remainder q w := by
  rw [actual_normal_cut,mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,channel_trace,channel_trace,channel_split,channel_split,←bonds_scan q hq]
  unfold remainder
  ring

#print axioms local_phase
#print axioms actual_planar_phase
end AdS5CFT4.Perturbative.Beta

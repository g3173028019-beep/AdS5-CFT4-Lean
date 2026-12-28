import AdS5CFT4.Gauge.MagneticIRBTZForms

/-! Actual static homogeneous A_v(r), A_z(r) perturbations, with
independent Cartan magnetic backgrounds. These are the genuine
finite-temperature EF Maxwell–CS rows of the five-dimensional
two-derivative STU action. Scalar/metric linear cross stress is
separate, and full UV AdS5 matching is not assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR
open Real Matrix Filter
open scoped Topology
open AdS5CFT4.Gauge.MagneticBTZ (f)
abbrev I := Fin 3⊕Fin 2

def potential (B:ℝ) (A C:ℝ→ℝ) (r x:ℝ) : I→ℝ
  | .inl i=>if i=0 then A r else if i=2 then C r else 0
  | .inr i=>if i=1 then B*x else 0

def dx (i:I) (F:ℝ→ℝ→ℝ) (r x:ℝ) : ℝ :=
  match i with
  | .inl j=>if j=1 then deriv (fun t=>F t x) r else 0
  | .inr j=>if j=0 then deriv (F r) x else 0

def actualF (B:ℝ) (A C:ℝ→ℝ) (r x:ℝ) : Matrix I I ℝ :=
  fun i j=>dx i (fun t y=>potential B A C t y j) r x-
    dx j (fun t y=>potential B A C t y i) r x

theorem actual_potential {r x a b:ℝ} {A C:ℝ→ℝ}
    (da:HasDerivAt A a r) (db:HasDerivAt C b r) (B:ℝ) :
    actualF B A C r x=fullField a b 0 B := by
  have D:deriv (fun t=>B*t) x=B:=by simpa using ((hasDerivAt_id x).const_mul B).deriv
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualF,potential,dx,fullField,extField,magField,da.deriv,db.deriv,D]

/-- Complement row of the literal antisymmetric 2+2 wedge. The actual
coordinate slots are (0,1,3,4), (0,2,3,4), (1,2,3,4). -/
def wedgeRow (F G:Matrix I I ℝ) (i j:Fin 3) : ℝ :=
  F (.inl i) (.inl j)*G (.inr 0) (.inr 1)
  -F (.inl i) (.inr 0)*G (.inl j) (.inr 1)
  +F (.inl i) (.inr 1)*G (.inl j) (.inr 0)
  +F (.inr 0) (.inr 1)*G (.inl i) (.inl j)
  -F (.inl j) (.inr 1)*G (.inl i) (.inr 0)
  +F (.inl j) (.inr 0)*G (.inl i) (.inr 1)

theorem wedge_original (a b e B A C E D:ℝ) (i j:Fin 3) :
    wedgeRow (fullField a b e B) (fullField A C E D) i j =
      D*extField a b e i j+B*extField A C E i j := by
  simp [wedgeRow,fullField,magField]
  ring

def radialU (ell:ℝ) (a:ℝ→ℝ) (r:ℝ) : ℝ := r/ell*a r
def radialV (ell H:ℝ) (b:ℝ→ℝ) (r:ℝ) : ℝ := ell/r*f ell H r*b r

def starProfile (ell H W B:ℝ) (a b:ℝ→ℝ) (r:ℝ) (i:Fin 3) : ℝ :=
  starExternal ell H W r (a r) (b r) 0 B i

/-- Actual exterior derivative d(*5F) in the two indicated rows; the
remaining time-longitudinal row is zero by stationarity. The magnetic
dual has only external support and its derivative has no plane slots. -/
def dStarRows (ell H W B:ℝ) (a b:ℝ→ℝ) (r:ℝ) : ℝ×ℝ :=
  (-deriv (fun t=>starProfile ell H W B a b t 0) r,
    deriv (fun t=>starProfile ell H W B a b t 2) r)

theorem original_dStar {ell W r u v:ℝ} (he:0<ell) (hw:0<W) (hr:0<r)
    (H B:ℝ) {a b:ℝ→ℝ}
    (du:HasDerivAt (radialU ell a) u r) (dv:HasDerivAt (radialV ell H b) v r) :
    dStarRows ell H W B a b r=(-W*v,W*u) := by
  have E0:(fun t=>starProfile ell H W B a b t 0)=ᶠ[𝓝 r]
      (fun t=>W*radialV ell H b t):=(eventually_gt_nhds hr).mono fun t ht=>by
    have G:=congrFun (hodge_external he ht hw H (a t) (b t) 0 B) 0
    dsimp only [starProfile]
    rw [G]
    simp [radialV]
    ring
  have E2:(fun t=>starProfile ell H W B a b t 2)=ᶠ[𝓝 r]
      (fun t=>W*radialU ell a t):=(eventually_gt_nhds hr).mono fun t ht=>by
    have G:=congrFun (hodge_external he ht hw H (a t) (b t) 0 B) 2
    dsimp only [starProfile]
    rw [G]
    simp [radialU]
    ring
  unfold dStarRows
  rw [((dv.const_mul W).congr_of_eventuallyEq E0).deriv,
      ((du.const_mul W).congr_of_eventuallyEq E2).deriv]
  simp

def originalSelected (ell H W B:ℝ) (a b:ℝ→ℝ) (r:ℝ)
    (A C:ℝ) : Prop :=
  (dStarRows ell H W B a b r).1+wedgeRow (fullField A C 0 B) (fullField 0 0 0 B) 0 1=0 ∧
  (dStarRows ell H W B a b r).2+wedgeRow (fullField A C 0 B) (fullField 0 0 0 B) 1 2=0

/-- A,C are the sums of the other two Cartan electric amplitudes, each
with equal background B. The selected linearized d*F_i+F_j∧F_k=0
equations have a fixed, independent magnetic coefficient. -/
theorem original_equations {ell W r u v:ℝ} (he:0<ell) (hw:0<W) (hr:0<r)
    (H B:ℝ) {a b:ℝ→ℝ}
    (du:HasDerivAt (radialU ell a) u r) (dv:HasDerivAt (radialV ell H b) v r)
    (A C:ℝ) :
    originalSelected ell H W B a b r A C ↔
      v=-(B/W)*A ∧ u=-(B/W)*C := by
  rw [originalSelected,original_dStar he hw hr H B du dv,wedge_original,wedge_original]
  norm_num [extField]
  constructor <;> rintro ⟨x,y⟩
  · constructor <;> field_simp <;> linarith
  · constructor
    · rw [x];field_simp [hw.ne'] <;>ring
    · rw [y];field_simp [hw.ne'] <;>ring

#print axioms actual_potential
#print axioms original_dStar
#print axioms original_equations
end AdS5CFT4.Gauge.MagneticIR

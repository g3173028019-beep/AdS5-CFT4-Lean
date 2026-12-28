import AdS5CFT4.Moduli.D3Newton

/-! The planar D3 black brane in regular ingoing coordinates
ds²=−F(r)dv²+2dv dr+(r/L)²dx⃗². All Christoffels are computed from
the actual first derivatives of this metric; no ansatz for their trace
or for the field equation is supplied. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black
open Matrix Filter
open scoped BigOperators Topology

inductive Ix | v | r | x (i : Fin 3) deriving DecidableEq
open Ix
def sum5 (f : Ix→ℝ) := f v + f r + ∑ i : Fin 3, f (x i)
def metric (L u f : ℝ) : Ix → Ix → ℝ
  | v,v => -f
  | v,r | r,v => 1
  | x i,x j => if i=j then u^2/L^2 else 0
  | _,_ => 0

def inverse (L u f : ℝ) : Ix → Ix → ℝ
  | v,r | r,v => 1
  | r,r => f
  | x i,x j => if i=j then L^2/u^2 else 0
  | _,_ => 0

def delta : Ix→Ix→ℝ := fun i j ↦ if i=j then 1 else 0

theorem genuine_inverse {L u : ℝ} (hL : 0<L) (hu : 0<u) (f : ℝ) (i j : Ix) :
    sum5 (fun k ↦ inverse L u f i k * metric L u f k j) = delta i j := by
  cases i <;> cases j <;> simp [sum5,inverse,metric,delta,ite_mul,mul_ite]
  all_goals split_ifs
  all_goals try simp_all
  all_goals field_simp [hL.ne',hu.ne']

def metricJet (L u df : ℝ) : Ix → Ix → ℝ
  | v,v => -df
  | x i,x j => if i=j then 2*u/L^2 else 0
  | _,_ => 0

/-- Coordinate derivative of any translation-invariant component. -/
def coordPartial (i : Ix) (f : ℝ→ℝ) (u : ℝ) : ℝ := if i=r then deriv f u else 0

theorem genuine_dmetric {F : ℝ→ℝ} {u df : ℝ} (d : HasDerivAt F df u) (L : ℝ) (a b : Ix) :
    deriv (fun t ↦ metric L t (F t) a b) u = metricJet L u df a b := by
  cases a <;> cases b <;> simp only [metric,metricJet]
  all_goals first | exact d.neg.deriv | exact (hasDerivAt_const _ _).deriv | skip
  split_ifs
  · convert (((hasDerivAt_id u).pow 2).div_const (L^2)).deriv using 1 <;> simp
  · exact (hasDerivAt_const _ _).deriv

def christoffel (L : ℝ) (F : ℝ→ℝ) (u : ℝ) (k a b : Ix) : ℝ :=
  sum5 (fun p ↦ inverse L u (F u) k p / 2 *
    (coordPartial a (fun t ↦ metric L t (F t) p b) u +
     coordPartial b (fun t ↦ metric L t (F t) p a) u -
     coordPartial p (fun t ↦ metric L t (F t) a b) u))

def symbols (L u f df : ℝ) : Ix → Ix → Ix → ℝ
  | v,v,v => df/2
  | r,v,v => f*df/2
  | r,v,r | r,r,v => -df/2
  | v,x i,x j => if i=j then -u/L^2 else 0
  | r,x i,x j => if i=j then -f*u/L^2 else 0
  | x i,r,x j | x i,x j,r => if i=j then 1/u else 0
  | _,_,_ => 0

/-- No diagonal-coordinate singularity at F=0. -/
theorem christoffel_components {F : ℝ→ℝ} {u df L : ℝ} (hL : 0<L) (hu : 0<u)
    (d : HasDerivAt F df u) (k a b : Ix) :
    christoffel L F u k a b = symbols L u (F u) df k a b := by
  unfold christoffel coordPartial
  simp only [genuine_dmetric d]
  cases k <;> cases a <;> cases b <;>
    simp [symbols,metricJet,inverse,sum5,ite_mul,mul_ite,ite_div,Fin.sum_univ_three]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [hL.ne',hu.ne'] <;> ring

#print axioms genuine_inverse
#print axioms christoffel_components
end AdS5CFT4.Moduli.Black

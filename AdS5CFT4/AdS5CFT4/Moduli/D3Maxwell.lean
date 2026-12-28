import AdS5CFT4.Moduli.D3BlackRicci
import AdS5CFT4.Gauge.HotShearAction

/-! The equal-Cartan-charge electric truncation, canonical 5d normalization
R+12/L²−F²/4. Starting with the actual exterior derivative and metric
inverse we contract the Maxwell source, conserved flux and its CS wedge.
The volume determinant is reused from the measured shear-action metric
at zero deformation and arbitrary, *not* necessarily neutral, lapse. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Black Black.Ix Gauge.HotShear Filter Set
open scoped Topology BigOperators

def avec (φ : ℝ→ℝ) (u : ℝ) : Ix→ℝ | v=>φ u | _=>0
def exF (φ : ℝ→ℝ) (u : ℝ) (a b : Ix) := coordPartial a (fun s ↦ avec φ s b) u -
  coordPartial b (fun s ↦ avec φ s a) u
def electric (e : ℝ) : Ix→Ix→ℝ | r,v=>e | v,r=> -e | _,_=>0

theorem exterior_electric {φ : ℝ→ℝ} {e u : ℝ} (h : HasDerivAt φ e u) (a b : Ix) :
    exF φ u a b=electric e a b := by
  cases a <;> cases b <;> simp [exF,coordPartial,avec,electric,h.deriv]

def raised (L u f : ℝ) (ω : Ix→Ix→ℝ) (a b : Ix) := sum5 (fun i ↦
  sum5 (fun j ↦ inverse L u f a i*inverse L u f b j*ω i j))
def invariant (L u f : ℝ) (ω : Ix→Ix→ℝ) := sum5 (fun a ↦ sum5 (fun b ↦ ω a b*raised L u f ω a b))
def source (L u f : ℝ) (ω : Ix→Ix→ℝ) (a b : Ix) :=
  (sum5 (fun i ↦ sum5 (fun j ↦ ω a i*inverse L u f i j*ω b j))-
   metric L u f a b*invariant L u f ω/6)/2

theorem pure_raised (L u f e : ℝ) (a b : Ix) : raised L u f (electric e) a b= -electric e a b := by
  cases a <;> cases b <;> simp [raised,sum5,inverse,electric]
  <;> ring

theorem electric_invariant (L u f e : ℝ) : invariant L u f (electric e)= -2*e^2 := by
  simp [invariant,sum5,pure_raised,electric]
  ring

def sourceCoeff (L u f e : ℝ) : Ix→Ix→ℝ
  | v,v=>f*e^2/3 | v,r | r,v=> -e^2/3
  | x i,x j=>if i=j then u^2*e^2/(6*L^2) else 0
  | _,_=>0

theorem source_components (L u f e : ℝ) (a b : Ix) :
    source L u f (electric e) a b=sourceCoeff L u f e a b := by
  cases a <;> cases b <;> simp [source,sourceCoeff,electric_invariant,metric,inverse,sum5,electric]
  all_goals try split_ifs
  all_goals ring

/-- F∧F vanishes identically, including non-distinct directions, so the
minimal-gauged-supergravity Chern–Simons force contributes nothing here. -/
theorem CS_vanishes (e : ℝ) (a b c d : Ix) :
    electric e a b*electric e c d-electric e a c*electric e b d+
    electric e a d*electric e b c=0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [electric] <;> ring

def fiveVol (L u f : ℝ) := Real.sqrt (-((metricBlock ⟨u,L,f,0,0,0,0,0,0⟩).det))
theorem fiveVol_eq {L u : ℝ} (hL : 0<L) (hu : 0<u) (f : ℝ) : fiveVol L u f=(u/L)^3 :=
  volume_det _ hL hu

def current (L G : ℝ) (f φ : ℝ→ℝ) (u : ℝ) :=
  -fiveVol L u (f u)*raised L u (f u) (exF φ u) r v/(16*Real.pi*G)
def divF (L : ℝ) (f φ : ℝ→ℝ) (u : ℝ) (b : Ix) := sum5 (fun a ↦ coordPartial a
  (fun t ↦ fiveVol L t (f t)*raised L t (f t) (exF φ t) a b) u)

theorem maxwell_components {L u : ℝ} (hL : 0<L) (hu : 0<u) (f φ E : ℝ→ℝ)
    (h : ∀t>0,HasDerivAt φ (E t) t) (b : Ix) :
    divF L f φ u b = if b=v then deriv (fun t ↦ -(t/L)^3*E t) u else 0 := by
  have e : (fun t ↦ fiveVol L t (f t)*raised L t (f t) (exF φ t) r b) =ᶠ[𝓝 u]
      (fun t ↦ -(t/L)^3*electric (E t) r b) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    rw [fiveVol_eq hL ht,show exF φ t = electric (E t) from funext₂ (exterior_electric (h _ ht)),
      pure_raised]
    ring
  simp only [divF,coordPartial,sum5,reduceCtorEq,ite_false,ite_true,Finset.sum_const_zero,
    zero_add,add_zero,e.deriv_eq]
  cases b <;> simp [electric]

#print axioms source_components
#print axioms maxwell_components
end AdS5CFT4.Moduli.Charge

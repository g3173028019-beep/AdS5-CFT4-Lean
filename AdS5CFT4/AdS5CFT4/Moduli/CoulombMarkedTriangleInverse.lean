import AdS5CFT4.Moduli.CoulombThresholdEuclideanInverse
import AdS5CFT4.Moduli.CoulombDistanceIsometry
import Mathlib.Data.Matrix.Basis
noncomputable section
namespace AdS5CFT4.Moduli.MarkedTriangle
open Matrix Finset StaticForce CoulombThreshold DistanceGeometry MultiPhoton
open scoped BigOperators

def colorTrace {N:ℕ}(a b:Fin N):ℂ:=
  (Matrix.single b.succ (0:Fin (N+1)) (1:ℂ)*
    bracket (Matrix.single 0 a.succ 1) (Matrix.single a.succ b.succ 1)).trace
lemma actual_color_trace {N:ℕ}(a b:Fin N):colorTrace a b=1:=by
  unfold colorTrace bracket
  rw [Matrix.single_mul_single_same,one_mul,
    Matrix.single_mul_single_of_ne (1:ℂ) a.succ b.succ 0 (Fin.succ_ne_zero b) 1,
    sub_zero,Matrix.single_mul_single_same,one_mul,Matrix.trace_single_eq_same]

def jointRead {N:ℕ}(g:ℝ)(x:Positions (N+1))(r s t:ℝ):ℝ:=
  ∑a:Fin N,∑b:Fin N,if a≠b ∧ probeMass g x a=r ∧ probeMass g x b=s ∧
    physicalMass g x a.succ b.succ=t then Complex.normSq (colorTrace a b) else 0

theorem true_channel_read {N:ℕ}(g:ℝ)(x:Positions (N+1))(inj:Function.Injective (probeMass g x))
   (a b:Fin N)(ab:a≠b)(t:ℝ):
   jointRead g x (probeMass g x a) (probeMass g x b) t=
     if physicalMass g x a.succ b.succ=t then 1 else 0:=by
  unfold jointRead
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp [ab,actual_color_trace]
    · intro j _ h
      have ne:probeMass g x j≠probeMass g x b:=fun E=>h (inj E)
      simp [ne]
    · intro H;exact (H (mem_univ b)).elim
  · intro i _ h
    have ne:probeMass g x i≠probeMass g x a:=fun E=>h (inj E)
    simp [ne]
  · intro H;exact (H (mem_univ a)).elim

lemma mass_diagonal {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)(a:Fin N):physicalMass g x a a=0:=by
  rw [norm_point_mass gp];simp
lemma mass_swap {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)(a b:Fin N):
    physicalMass g x a b=physicalMass g x b a:=by rw [norm_point_mass gp,norm_point_mass gp,norm_sub_rev]
lemma probe_mass_literal {N:ℕ}(g:ℝ)(x:Positions (N+1))(j:Fin N):
    probeMass g x j=physicalMass g x 0 j.succ:=rfl

/-- A geometric relation after matching the labels by the actual probe
mass measurement. This is the kinematic color-selection channel, not a
claim that the full quantum three-point spectral function is this sum. -/
theorem actual_matched_distances {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions (N+1))
   (ix:Function.Injective (probeMass g x))(iy:Function.Injective (probeMass g y))
   (σ:Equiv.Perm (Fin N))(matchMass:∀j,probeMass g x (σ j)=probeMass g y j)
   (obs:∀r s t, jointRead g x r s t=jointRead g y r s t):
   ∀a b,physicalMass g x (σ a).succ (σ b).succ=physicalMass g y a.succ b.succ:=by
  intro a b
  by_cases eq:a=b
  · subst b;rw [mass_diagonal gp,mass_diagonal gp]
  · let t:=physicalMass g y a.succ b.succ
    have H:jointRead g y (probeMass g y a) (probeMass g y b) t=1:=by
      rw [true_channel_read g y iy a b eq];simp [t]
    have K:jointRead g x (probeMass g x (σ a)) (probeMass g x (σ b)) t=1:=by
      rw [matchMass a,matchMass b,obs,H]
    rw [true_channel_read g x ix (σ a) (σ b) (fun q=>eq (σ.injective q))] at K
    by_contra ne
    have ne':physicalMass g x (σ a).succ (σ b).succ≠t:=ne
    simp [ne'] at K

def liftLabel {N:ℕ}(σ:Equiv.Perm (Fin N))(a:Fin (N+1)):Fin (N+1):=
  Fin.cases 0 (fun j=>(σ j).succ) a
lemma relabel_mass {N:ℕ}(g:ℝ)(x:Positions (N+1))(σ:Equiv.Perm (Fin N))(a b:Fin (N+1)):
   physicalMass g (fun i=>x (liftLabel σ i)) a b=physicalMass g x (liftLabel σ a) (liftLabel σ b):=rfl

theorem actual_marked_geometry {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions (N+1))
   (sx:∀a:Fin N,rootD x (probePairIndex a)≠0)(sy:∀a:Fin N,rootD y (probePairIndex a)≠0)
   (B C:RootPair (N+1)→FullScalarFrame)
   (ix:Function.Injective (probeMass g x))(iy:Function.Injective (probeMass g y))
   (lowQ:∀k<2*N,lowQCoefficient (probeSubtractedResponse g x B) k=lowQCoefficient (probeSubtractedResponse g y C) k)
   (jointObs:∀r s t,jointRead g x r s t=jointRead g y r s t):
   ∃(σ:Equiv.Perm (Fin N))(O:D3Transverse ≃ₗᵢ[ℝ] D3Transverse),∀j:Fin N,
     point y j.succ=point y 0+O (point x (σ j).succ-point x 0):=by
   obtain ⟨σ,H⟩:=actual_finite_lowQ_inverse gp gp x y sx sy B C lowQ
   have S:=actual_matched_distances gp x y ix iy σ H jointObs
   have M(a b:Fin (N+1)):physicalMass g (fun i=>x (liftLabel σ i)) a b=physicalMass g y a b:=by
     rw [relabel_mass]
     refine Fin.cases ?_ (fun i=>?_) a
     · refine Fin.cases ?_ (fun j=>?_) b
       · simp [liftLabel,mass_diagonal gp]
       · simpa [liftLabel,probe_mass_literal] using H j
     · refine Fin.cases ?_ (fun j=>?_) b
       · simp only [liftLabel,Fin.cases_succ,Fin.cases_zero]
         rw [mass_swap gp x,mass_swap gp y]
         exact H i
       · simpa [liftLabel] using S i j
   obtain ⟨O,D⟩:=labeled_mass_recovers_vacuum gp (fun i=>x (liftLabel σ i)) y 0 M
   refine ⟨σ,O,?_⟩
   intro j
   simpa [point,liftLabel] using D j.succ
#print axioms actual_color_trace
#print axioms actual_matched_distances
#print axioms actual_marked_geometry
end AdS5CFT4.Moduli.MarkedTriangle

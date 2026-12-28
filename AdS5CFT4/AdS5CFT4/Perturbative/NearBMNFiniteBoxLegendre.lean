import AdS5CFT4.Perturbative.NearBMNFiniteBoxModes

/-! First-order Legendre transform at fixed canonical momentum.
For the real quadratic kinetic term, the dependence of the
velocity on the perturbation cancels at first order. This
justifies minus the quartic Lagrangian evaluated on free
canonical velocities in the selected Hamiltonian matrix
element, rather than reusing its LSZ normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN.FiniteBox
open Finset Complex MeasureTheory
open AdS5CFT4.Protected.Gaussian PPWave

def legendreDensity {d:ℕ}(p:Fin d→ℝ)(v:ℝ→Fin d→ℝ)(V:ℝ)(L4:ℝ→ℝ)(ε:ℝ):ℝ:=
  (∑ i,p i*v ε i)-(1/2*(∑i,v ε i^2)-V+ε*L4 ε)

theorem legendre_first_order {d:ℕ}(p dv:Fin d→ℝ)(v:ℝ→Fin d→ℝ)
    (V:ℝ)(L4:ℝ→ℝ)(d4:ℝ)
    (hV:∀i,HasDerivAt (fun ε=>v ε i) (dv i) 0)
    (h0:v 0=p)(h4:HasDerivAt L4 d4 0):
    HasDerivAt (legendreDensity p v V L4) (-L4 0) 0:=by
  unfold legendreDensity
  have F:HasDerivAt (fun ε:ℝ=>∑i,p i*v ε i) (∑i,p i*dv i) 0:=by
    convert (HasDerivAt.sum (u:=Finset.univ) (fun i _=>(hV i).const_mul (p i))) using 1
    funext x
    simp [Finset.sum_apply]
  have G:HasDerivAt (fun ε:ℝ=>∑i,v ε i^2) (∑i,(2:ℝ)*v 0 i*dv i) 0:=by
    have Q(i:Fin d):HasDerivAt (fun ε=>v ε i^2) (2*v 0 i*dv i) 0:=by
      convert (hV i).pow 2 using 1
      simp
    convert (HasDerivAt.sum (u:=Finset.univ) (fun i _=>Q i)) using 1
    funext x
    simp [Finset.sum_apply]
  have H:=F.sub (((G.const_mul (1/2:ℝ)).sub_const V).add ((hasDerivAt_id' 0).mul h4))
  apply H.congr_deriv
  rw [h0]
  simp only [one_mul,zero_mul,add_zero]
  have E:(∑ i, (2:ℝ)*p i*dv i)=2*(∑i,p i*dv i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E]
  ring

def Kappa(tension:ℝ):ℝ:=2*Real.pi/tension
def boxLength(Jplus tension:ℝ):ℝ:=2*Real.pi*Jplus/tension

def selectedVertex(a p:ℝ):Poly:=
  sourceAction (a:ℂ) polarGram 0 (legs (boxOmega p) (boxOmega p)) (legs p (-p))

def selectedQuarticEnergy(a p L κ:ℝ):ℂ:=
  -(κ:ℂ)*(∫σ in (0:ℝ)..L,
     inner pairVector (normalWeighted (selectedVertex a p) (amp4 (boxOmega p) L p σ)))

/-- The actual finite-volume diagonal interaction matrix element.
The selected normal-ordering prescription, perturbative closure
of the highest-charge sector and physical GS inputs are kept
explicit in the accompanying scope note. -/
theorem measured_quartic_shift(a p κ:ℝ){L:ℝ}(hL:0<L):
    selectedQuarticEnergy a p L κ=((-2*(1-2*a)*κ/L*p^2:ℝ):ℂ):=by
  have H(d:Fin 4→₀ℕ)(hd:d∈(selectedVertex a p).support):quarticLabel d:=
    action_quartic _ _ _ _ _ _ hd
  unfold selectedQuarticEnergy
  simp_rw [weighted_expectation _ _ H,four_mode_factor (boxOmega_pos p) hL]
  rw [selectedVertex,opposite_sphere_vertex]
  simp
  push_cast
  have W:(boxOmega p:ℂ)≠0:=by exact_mod_cast (boxOmega_pos p).ne'
  have B:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  field_simp [W,B]
  ring

theorem normalized_Jplus_quartic(a p:ℝ){Jplus tension:ℝ}(hJ:0<Jplus)(hT:0<tension):
    selectedQuarticEnergy a p (boxLength Jplus tension) (Kappa tension)=
      ((-2*(1-2*a)*p^2/Jplus:ℝ):ℂ):=by
  rw [measured_quartic_shift a p (Kappa tension) (by unfold boxLength;positivity)]
  unfold boxLength Kappa
  push_cast
  have HJ:(Jplus:ℂ)≠0:=by exact_mod_cast hJ.ne'
  have HT:(tension:ℂ)≠0:=by exact_mod_cast hT.ne'
  have HP:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [HJ,HT,HP] <;> ring

#print axioms legendre_first_order
#print axioms measured_quartic_shift
#print axioms normalized_Jplus_quartic
end AdS5CFT4.Perturbative.NearBMN.FiniteBox

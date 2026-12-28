import AdS5CFT4.Gauge.STUCyclotronWard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Weakly gauge two independent plane R rotations, leaving the
third source flat. Gauging the entire anomalous three-Cartan group
would not be legitimate here. The Weyl representation weights
are the independently checked Λ²4 charges in Protected.Cartan.
A fixed neutralizing charge background cancels equilibrium Gauss
law; it carries no fluctuating current or momentum. Homogeneous
electric perturbations cannot activate F∧F or a curvature anomaly.
The leading derivative medium constitutive law is separately input. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Matrix Complex Finset
open scoped BigOperators
abbrev R2:=Fin 2→ℝ
abbrev C2:=Fin 2→ℂ
abbrev C4:=Fin 4→ℂ

/-- Physical four left Weyl charges of the two Cartan planes. -/
def restrictedWeights(q:R2):Fin 4→ℝ:=
  ![(q 0+q 1)/2,(q 0-q 1)/2,(-q 0+q 1)/2,(-q 0-q 1)/2]
theorem two_plane_anomaly_free(q p k:R2):
    (∑a:Fin 4,restrictedWeights q a)=0∧
    (∑a:Fin 4,restrictedWeights q a*restrictedWeights p a*restrictedWeights k a)=0:=by
  constructor <;>norm_num [restrictedWeights,Fin.sum_univ_four] <;>ring

def phase(s:ℂ)(t:ℝ):ℂ:=Complex.exp (s*(t:ℂ))
def potential(s a:ℂ)(t:ℝ)(i:Fin 4):ℂ:=if i=2 then a*phase s t else 0
def efield(s a:ℂ):ℂ:= -s*a
/-- Coordinate derivative of the homogeneous potential along the
literal time direction; all spatial coordinate derivatives zero. -/
def curl(s a:ℂ)(t:ℝ)(i j:Fin 4):ℂ:=
  (if i=0 then deriv (fun z=>potential s a z j) t else 0)-
    (if j=0 then deriv (fun z=>potential s a z i) t else 0)
def eta(i:Fin 4):ℝ:=if i=0 then -1 else 1
def raised(s a:ℂ)(t:ℝ)(i j:Fin 4):ℂ:=(eta i:ℂ)*(eta j:ℂ)*curl s a t i j
def divergence(s a:ℂ)(t:ℝ)(j:Fin 4):ℂ:=deriv (fun z=>raised s a z 0 j) t

theorem phase_jet(s:ℂ)(t:ℝ):HasDerivAt (phase s) (s*phase s t) t:=by
  unfold phase
  exact (((hasDerivAt_id' t).ofReal_comp.const_mul s).cexp).congr_deriv (by simp;ring)

theorem source_potential_jet(s a:ℂ)(t:ℝ)(i:Fin 4):
    deriv (fun z=>potential s a z i) t=if i=2 then a*s*phase s t else 0:=by
  unfold potential
  split_ifs with h
  · convert ((phase_jet s t).const_mul a).deriv using 1 <;>ring
  · simp

theorem actual_raised_curl(s a:ℂ)(t:ℝ)(i j:Fin 4):
    raised s a t i j=if i=0∧j=2 then efield s a*phase s t
      else if i=2∧j=0 then -efield s a*phase s t else 0:=by
  unfold raised curl
  simp_rw [source_potential_jet]
  fin_cases i <;>fin_cases j <;>norm_num [eta,efield] <;>ring_nf <;>simp

theorem actual_divergence(s a:ℂ)(t:ℝ)(j:Fin 4):
    divergence s a t j=if j=2 then s*efield s a*phase s t else 0:=by
  unfold divergence
  simp_rw [actual_raised_curl]
  fin_cases j <;>norm_num
  rw [(phase_jet s t).deriv]
  ring

/-- The independent immobile compensating density is required by
the Maxwell equation. Its absence is not swept into a boundary
condition. It carries no spatial current response. -/
def current(n J:ℂ)(s:ℂ)(t:ℝ)(j:Fin 4):ℂ:=
  (if j=0 then n+(-n) else 0)+(if j=2 then J*phase s t else 0)
def mixed(e:ℝ)(n J:ℂ)(s a:ℂ)(t:ℝ)(j:Fin 4):ℂ:=
  divergence s a t j+(e:ℂ)^2*current n J s t j

theorem actual_mixed_two_photons(e:ℝ)(n J a:C2)(s:ℂ):
    (∀i:Fin 2,∀t j,mixed e (n i) (J i) s (a i) t j=0)↔
      ∀i:Fin 2,s*efield s (a i)+(e:ℂ)^2*J i=0:=by
  constructor
  · intro H i
    have H0:=H i 0 2
    simpa [mixed,actual_divergence,current,phase] using H0
  · intro H i t j
    unfold mixed current
    rw [actual_divergence]
    simp only [add_neg_cancel,ite_self,zero_add]
    split_ifs with h
    · linear_combination phase s t*(H i)
    · simp

theorem actual_energy_ward_jet(n E:ℝ):
    (STUCyclotron.force (E:ℂ) 0 n 0 1)=n*E:=by
  norm_num [STUCyclotron.force,STUCyclotron.sourceF,STUCyclotron.current,Fin.sum_univ_four]
  ring

#print axioms two_plane_anomaly_free
#print axioms actual_raised_curl
#print axioms actual_mixed_two_photons
#print axioms actual_energy_ward_jet
end AdS5CFT4.Gauge.STUGaugedPlasma

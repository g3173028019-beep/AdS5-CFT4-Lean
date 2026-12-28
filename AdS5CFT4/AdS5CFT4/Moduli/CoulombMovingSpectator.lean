import AdS5CFT4.Moduli.CoulombKineticNoCollision
/-! Original finite-color spectator scalar potential on an arbitrary
commuting Cartan background, which may depend on time. One active
transverse scalar has no self-commutator, so this selected potential
is exactly quadratic, not just a mass Hessian approximation. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingSpectator
open Matrix Finset
open scoped Matrix BigOperators ComplexConjugate

def spectator {N:ℕ}(q:Fin 6)(A:Color N):Scalars N:=fun I=>if I=q then A else 0

theorem spectator_H {N:ℕ}(q:Fin 6){A:Color N}(hA:A.IsHermitian):HermitianScalars (spectator q A):=by
  intro I;by_cases h:I=q <;> simp [spectator,h,hA]

theorem spectator_bracket {N:ℕ}(q:Fin 6)(A:Color N)(I J:Fin 6):
    bracket (spectator q A I) (spectator q A J)=0:=by
  by_cases h:I=q <;> by_cases e:J=q <;>simp [spectator,h,e,bracket]

theorem exact_spectator_potential {N:ℕ}(g:ℝ)(x:Positions N)(q:Fin 6){A:Color N}(hA:A.IsHermitian)
    (orth:∀a b:Fin N,displacement x a b q=0):
    scalarPotential g (shiftedScalars x (spectator q A) 1)=
      (∑a,∑b,massSq (displacement x a b)*Complex.normSq (A a b))/(2*g^2):=by
  rw [scalarPotential_shift_exact g x (spectator_H q hA)]
  have C:residualCoefficient g x (spectator q A) 1=quadraticCoefficient g x (spectator q A):=by
    simp [residualCoefficient,quadraticCoefficient,spectator_bracket]
  rw [C,quadraticCoefficient_roots]
  have W(a b:Fin N):wedgeSq (displacement x a b) (fun I=>spectator q A I a b)=
      2*(massSq (displacement x a b)*Complex.normSq (A a b)):=by
    rw [wedge_gram]
    have L:longitudinal (displacement x a b) (fun I=>spectator q A I a b)=0:=by
      simp only [longitudinal,spectator,Matrix.ite_apply,Matrix.zero_apply,mul_ite,mul_zero]
      simp [orth]
    have R:rootNormSq (fun I=>spectator q A I a b)=Complex.normSq (A a b):=by
      simp only [rootNormSq,spectator,Matrix.ite_apply,Matrix.zero_apply,apply_ite Complex.normSq,Complex.normSq_zero];simp
    rw [L,R,Complex.normSq_zero,sub_zero]
  simp_rw [W,←mul_sum]
  by_cases hg:g=0
  · simp [hg]
  · field_simp [hg] <;>ring

def rootPair(w:ℂ):Color 2:=!![0,w;conj w,0]
def position(b u t:ℝ):Positions 2:=fun a I=>if a=0 then (![b,u*t,0,0,0,0]:RealSix) I else 0
def velPosition(u:ℝ):Positions 2:=position 0 u 1
def sampleFields(b u t:ℝ)(w:ℂ):Scalars 2:=shiftedScalars (position b u t) (spectator 2 (rootPair w)) 1

theorem rootPair_H(w:ℂ):(rootPair w).IsHermitian:=by
  apply Matrix.IsHermitian.ext;intro a b;fin_cases a <;>fin_cases b <;>simp [rootPair]

theorem sample_mass(b u t:ℝ):massSq (displacement (position b u t) 0 1)=b^2+u^2*t^2:=by
  simp [massSq,displacement,position,Fin.sum_univ_succ];ring

theorem sample_potential(g b u t:ℝ)(w:ℂ):
    scalarPotential g (sampleFields b u t w)=(b^2+u^2*t^2)*Complex.normSq w/g^2:=by
  rw [sampleFields,exact_spectator_potential g _ _ (rootPair_H w)
    (fun a b=>by fin_cases a <;>fin_cases b <;>simp [displacement,position])]
  simp only [Fin.sum_univ_two]
  simp [rootPair,Complex.normSq_conj,sample_mass,flip_massSq]
  ring

theorem sample_position_jet(b u t:ℝ)(a:Fin 2)(I:Fin 6):
    HasDerivAt (fun s:ℝ=>position b u s a I) (velPosition u a I) t:=by
  fin_cases a <;>fin_cases I <;>
    simp [position,velPosition] <;>
    first | exact hasDerivAt_const t _ | simpa using (hasDerivAt_id t).const_mul u

#print axioms exact_spectator_potential
#print axioms sample_potential
#print axioms sample_position_jet
end AdS5CFT4.Moduli.MovingSpectator

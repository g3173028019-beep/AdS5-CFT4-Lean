import AdS5CFT4.Moduli.ChargeCovariance
import AdS5CFT4.Moduli.CoulombThresholdBrane
/-! Canonical electric/magnetic Cartan root charges and actual BPS
mass-gradient scalar source for a selected (p,q) string/dyon.
The integer lattice and existence of such selected asymptotic
dyons are physical inputs, not a claim of the full spectrum.
The canonical diagonal matrix convention is g²=2π/Im τ. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonStatic
open UpperHalfPlane StaticForce Real Complex Finset
open scoped BigOperators ComplexConjugate
structure Charge where
 p:ℤ
 q:ℤ
def period(c:Charge)(τ:ℍ):ℂ:=chargePeriod c.p c.q τ
def electricFactor(g:ℝ)(τ:ℍ)(c:Charge):ℝ:=g*((c.p:ℝ)-(c.q:ℝ)*τ.re)
def magneticFactor(g:ℝ)(c:Charge):ℝ:=2*π/g*(c.q:ℝ)
def electricSource{N:ℕ}(g:ℝ)(τ:ℍ)(c:Charge)(a b:Fin N)(i:Fin N):ℝ:=
 electricFactor g τ c*root a b i
def magneticSource{N:ℕ}(g:ℝ)(c:Charge)(a b:Fin N)(i:Fin N):ℝ:=
 magneticFactor g c*root a b i
lemma period_re(c:Charge)(τ:ℍ): (period c τ).re=(c.p:ℝ)-(c.q:ℝ)*τ.re:=by
 simp [period,chargePeriod,Complex.mul_re]
lemma period_im(c:Charge)(τ:ℍ): (period c τ).im= -(c.q:ℝ)*τ.im:=by
 simp [period,chargePeriod,Complex.mul_im]
theorem physical_electric_factor(g:ℝ)(τ:ℍ)(c:Charge):
 electricFactor g τ c=g*(period c τ).re:=by rw [period_re];rfl
theorem physical_magnetic_factor{g:ℝ}(gp:0<g)(τ:ℍ)(c:Charge)(coupling:g^2=2*π/τ.im):
 magneticFactor g c= -g*(period c τ).im:=by
 rw [period_im]
 unfold magneticFactor
 have A:g^2*τ.im=2*π:=by rw [coupling];field_simp [τ.im_pos.ne']
 field_simp [gp.ne']
 nlinarith only [congrArg (fun z:ℝ=>z*(c.q:ℝ)) A]
theorem period_nonzero(c:Charge)(τ:ℍ)(h:c.p≠0∨c.q≠0):period c τ≠0:=by
 intro E
 have I:=congrArg Complex.im E
 rw [period_im,Complex.zero_im] at I
 have Q:(c.q:ℝ)=0:=by
  rcases mul_eq_zero.mp I with H|H
  · exact neg_eq_zero.mp H
  · exact (τ.im_pos.ne' H).elim
 have q0:c.q=0:=by exact_mod_cast Q
 have P:=congrArg Complex.re E
 simp [period_re,q0] at P
 have p0:c.p=0:=by exact_mod_cast P
 exact (h.elim (fun Z=>Z p0) (fun Z=>Z q0))
def dyonMass{N:ℕ}(g:ℝ)(τ:ℍ)(c:Charge)(x:Positions N)(a b:Fin N):ℝ:=
 ‖period c τ‖*physicalMass g x a b
def scalarSource{N:ℕ}(g:ℝ)(τ:ℍ)(c:Charge)(x:Positions N)(a b:Fin N)(i:Fin N)(I:Fin 6):ℝ:=
 ‖period c τ‖*scalarCharge g x a b i I
theorem actual_dyon_mass_gradient{N:ℕ}{g:ℝ}(gp:0<g)(τ:ℍ)(c:Charge)
 (x y:Positions N)(a b:Fin N)(h:displacement x a b≠0):
 HasDerivAt (fun t:ℝ=>dyonMass g τ c (fun i I=>x i I+t*y i I) a b)
  (∑i:Fin N,∑I:Fin 6,scalarSource g τ c x a b i I*y i I) 0:=by
 have D:=(root_mass_gradient gp x y a b h).const_mul ‖period c τ‖
 apply D.congr_deriv
 unfold scalarSource
 rw [mul_sum]
 simp_rw [mul_sum]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro I _
 ring
theorem string_period_norm(c:Charge)(τ:ℍ):
 ‖period c τ‖=sqrt (stringFactorSq c.p c.q τ.re τ.im):=by
 rw [←normSq_chargePeriod,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
 rfl
theorem actual_dyon_string_mass{N:ℕ}{α:ℝ}(ap:0<α)(g:ℝ)(τ:ℍ)(c:Charge)(x:Positions N)
 (a b:Fin N):
 dyonMass g τ c x a b=(stringTension α*sqrt (stringFactorSq c.p c.q τ.re τ.im))*
   ‖AdS5CFT4.Moduli.CoulombThreshold.centerD3 α g x b-AdS5CFT4.Moduli.CoulombThreshold.centerD3 α g x a‖:=by
 unfold dyonMass
 rw [string_period_norm]
 have E:=open_string_mass ap (fun i I=>g*x i I) a b
 change stringTension α*‖AdS5CFT4.Moduli.CoulombThreshold.centerD3 α g x b-AdS5CFT4.Moduli.CoulombThreshold.centerD3 α g x a‖=physicalMass g x a b at E
 rw [←E]
 ring
#print axioms physical_magnetic_factor
#print axioms actual_dyon_mass_gradient
#print axioms actual_dyon_string_mass
end AdS5CFT4.Moduli.DyonStatic

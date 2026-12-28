import AdS5CFT4.Protected.GiantWorldvolumeFrequency
import AdS5CFT4.Moduli.GlobalKGMultiplicity

/-! Actual scalar modes in the worldvolume time and real S³
geodesic Laplacian. Reuse the independently checked four-real-
coordinate solid harmonic geometry and faithful sphere restriction.
The physical local E-L equations use the momenta of the quadratic
DBI density: z̈−Δz+z=0, ü−Δu−2v̇=0, v̈−Δv+2u̇=0.
This is the selected bosonic classical fluctuation problem, not a
full quantum D3 worldvolume open-string partition function. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open MvPolynomial Finset Complex
open AdS5CFT4.Moduli.GlobalKG.Angular (V Harmonic qFrame circle circleEval evalReal angularLB SpherePoint restriction real_sphere_restriction_injective)
open scoped Classical

def timeWave(w t:ℝ):ℂ:=Complex.exp (Complex.I*(w:ℂ)*(t:ℂ))
lemma timeWave_deriv(w t:ℝ):HasDerivAt (timeWave w) ((Complex.I*(w:ℂ))*timeWave w t) t:=by
 have H:=(((hasDerivAt_id' t).ofReal_comp).const_mul (Complex.I*(w:ℂ))).cexp
 unfold timeWave
 convert H using 1 <;>simp [mul_comm]

def harmonicMode{l:ℕ}(p:Harmonic l)(w:ℝ)(a:ℂ)(t:ℝ)(x:V):ℂ:=a*timeWave w t*evalReal p.val.val x

lemma mode_time_first{l:ℕ}(p:Harmonic l)(w:ℝ)(a:ℂ)(t:ℝ)(x:V):
 deriv (fun t=>harmonicMode p w a t x) t=(Complex.I*(w:ℂ))*harmonicMode p w a t x:=by
 have D:=((timeWave_deriv w t).const_mul a).mul_const (evalReal p.val.val x)
 have E:=D.deriv
 change deriv (fun t=>harmonicMode p w a t x) t=_ at E
 rw [E];unfold harmonicMode;ring

lemma mode_time_second{l:ℕ}(p:Harmonic l)(w:ℝ)(a:ℂ)(t:ℝ)(x:V):
 deriv (deriv (fun t=>harmonicMode p w a t x)) t=-(w:ℂ)^2*harmonicMode p w a t x:=by
 have E:(deriv (fun t=>harmonicMode p w a t x))=fun t=>(Complex.I*(w:ℂ))*harmonicMode p w a t x:=funext fun t=>mode_time_first p w a t x
 rw [E,deriv_const_mul_field,mode_time_first]
 linear_combination (w:ℂ)^2*harmonicMode p w a t x*Complex.I_sq

def lapSphere(f:V→ℂ)(x:V):ℂ:=∑e:Fin 3,deriv (deriv (fun t=>f (circle x (qFrame x e) t))) 0

theorem mode_space_LB{l:ℕ}(p:Harmonic l)(w:ℝ)(a:ℂ)(t:ℝ)(x:V)(hx:AdS5CFT4.Moduli.GlobalKG.Angular.dot x x=1):
 lapSphere (harmonicMode p w a t) x=-(angularEigen l:ℂ)*harmonicMode p w a t x:=by
 unfold lapSphere harmonicMode
 let K:=a*timeWave w t
 have E(e:Fin 3):deriv (deriv (fun r=>K*evalReal p.val.val (circle x (qFrame x e) r))) 0=
  K*deriv (deriv (circleEval p.val.val x (qFrame x e))) 0:=by
  change deriv (deriv (fun r=>K*circleEval p.val.val x (qFrame x e) r)) 0=_
  rw [deriv_const_mul_field',deriv_const_mul_field]
 change (∑e:Fin 3,deriv (deriv (fun r=>K*evalReal p.val.val (circle x (qFrame x e) r))) 0)=_
 simp_rw [E,←mul_sum]
 change K*angularLB p.val.val x=-(angularEigen l:ℂ)*(K*evalReal p.val.val x)
 rw [AdS5CFT4.Moduli.GlobalKG.Angular.physical_angular_eigen l p x hx]
 unfold angularEigen
 push_cast;ring

abbrev Field:=ℝ→V→ℂ

def transverseEL(f:Field)(t:ℝ)(x:V):ℂ:=deriv (deriv (fun t=>f t x)) t-lapSphere (f t) x+f t x

def polarEL(f g:Field)(t:ℝ)(x:V):ℂ:=deriv (deriv (fun t=>f t x)) t-lapSphere (f t) x-2*deriv (fun t=>g t x) t

def azimuthEL(f g:Field)(t:ℝ)(x:V):ℂ:=deriv (deriv (fun t=>g t x)) t-lapSphere (g t) x+2*deriv (fun t=>f t x) t

theorem transverse_residual{l:ℕ}(p:Harmonic l)(w:ℝ)(a:ℂ)(t:ℝ)(x:V)(hx:AdS5CFT4.Moduli.GlobalKG.Angular.dot x x=1):
 transverseEL (harmonicMode p w a) t x=((angularEigen l+1-w^2:ℝ):ℂ)*harmonicMode p w a t x:=by
 rw [transverseEL,mode_time_second,mode_space_LB p w a t x hx]
 push_cast;ring

theorem paired_residual{l:ℕ}(p:Harmonic l)(w:ℝ)(a b:ℂ)(t:ℝ)(x:V)(hx:AdS5CFT4.Moduli.GlobalKG.Angular.dot x x=1):
 polarEL (harmonicMode p w a) (harmonicMode p w b) t x=polarRow l w a b*timeWave w t*evalReal p.val.val x∧
 azimuthEL (harmonicMode p w a) (harmonicMode p w b) t x=azimuthRow l w a b*timeWave w t*evalReal p.val.val x:=by
 constructor
 · rw [polarEL,mode_time_second,mode_space_LB p w a t x hx,mode_time_first]
   unfold harmonicMode polarRow;push_cast;ring
 · rw [azimuthEL,mode_time_second,mode_space_LB p w b t x hx,mode_time_first]
   unfold harmonicMode azimuthRow;push_cast;ring

lemma nonzero_sphere_value{l:ℕ}(p:Harmonic l)(hp:p≠0):∃x:SpherePoint,evalReal p.val.val x.val≠0:=by
 by_contra H
 push_neg at H
 have E:restriction l p=restriction l 0:=by
  funext x
  change evalReal p.val.val x.val=evalReal (0:AdS5CFT4.Moduli.GlobalKG.Angular.P) x.val
  rw [H x];simp [evalReal]
 exact hp ((real_sphere_restriction_injective l) E)

theorem physical_transverse_spectrum{l:ℕ}(p:Harmonic l)(hp:p≠0)(w:ℝ)(hw:0≤w)(a:ℂ)(ha:a≠0):
 (∀t:ℝ,∀x:SpherePoint,transverseEL (harmonicMode p w a) t x.val=0)↔w=l+1:=by
 constructor
 · intro H
   obtain ⟨x,hx⟩:=nonzero_sphere_value p hp
   have E:=H 0 x
   rw [transverse_residual p w a 0 x.val x.property] at E
   have M:harmonicMode p w a 0 x.val≠0:=by unfold harmonicMode timeWave;simp [ha,hx]
   have R:((angularEigen l+1-w^2:ℝ):ℂ)=0:=(mul_eq_zero.mp E).resolve_right M
   exact (transverse_frequency l w hw).mp (Complex.ofReal_eq_zero.mp R)
 · intro h t x
   rw [transverse_residual p w a t x.val x.property]
   have E:angularEigen l+1-w^2=0:=(transverse_frequency l w hw).mpr h
   rw [E,Complex.ofReal_zero,zero_mul]

theorem physical_paired_spectrum{l:ℕ}(p:Harmonic l)(hp:p≠0)(w:ℝ)(hw:0≤w):
 (∃a b:ℂ,(a≠0∨b≠0)∧∀t:ℝ,∀x:SpherePoint,
  polarEL (harmonicMode p w a) (harmonicMode p w b) t x.val=0∧
  azimuthEL (harmonicMode p w a) (harmonicMode p w b) t x.val=0)↔w=l∨w=l+2:=by
 rw [←coupled_frequency l w hw]
 constructor
 · rintro ⟨a,b,H,eqn⟩
   obtain ⟨x,hx⟩:=nonzero_sphere_value p hp
   obtain ⟨E,D⟩:=eqn 0 x
   have R:=paired_residual p w a b 0 x.val x.property
   rw [R.1] at E;rw [R.2] at D
   have W:timeWave w 0≠0:=by simp [timeWave]
   exact ⟨a,b,H,((mul_eq_zero.mp E).resolve_right hx |> mul_eq_zero.mp).resolve_right W,((mul_eq_zero.mp D).resolve_right hx |> mul_eq_zero.mp).resolve_right W⟩
 · rintro ⟨a,b,H,E,D⟩
   refine ⟨a,b,H,?_⟩
   intro t x
   have R:=paired_residual p w a b t x.val x.property
   rw [E,zero_mul,zero_mul] at R
   simpa [D] using R

#print axioms mode_space_LB
#print axioms physical_transverse_spectrum
#print axioms physical_paired_spectrum
end AdS5CFT4.Protected.GiantFluct

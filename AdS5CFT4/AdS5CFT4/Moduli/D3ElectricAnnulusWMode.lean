import AdS5CFT4.Moduli.CoulombScalarPhotonAction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! Actual fixed external homogeneous electric connection acting on
the finite-color spectator scalar, with literal smooth spacetime
derivatives. One spatial Fourier momentum k; other momenta zero.
The effective signed unit charge times field is E1-E0. -/
noncomputable section
open scoped ContDiff
namespace AdS5CFT4.Moduli.ElectricAnnulus
open Gauge LandauW ScalarPhoton Complex
def electricA(E:ℝ)(μ:Space):Smooth:=if μ=1 then -(const (E:ℂ)*coord 0) else 0
theorem electricA_real(E:ℝ)(μ:Space):star (electricA E μ)=electricA E μ:=by
 unfold electricA
 split_ifs <;>simp [star_mul,star_const,Complex.star_def] <;>ring
theorem actual_relative_F(E:ℝ):photonF (electricA E) 0 1= -const (E:ℂ):=by
 unfold photonF electricA D
 norm_num
 rw [continuum.leibniz,show continuum.partialD 0 (const (E:ℂ))=0 from d_constant _ _,coord_deriv]
 simp
lemma smooth_derivative{f:ℝ→ℂ}(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (deriv f):=
 ContDiff.deriv' (by simpa using hf)
def timeProfile(f:ℝ→ℂ)(hf:ContDiff ℝ ∞ f):Smooth:=
 ⟨fun p=>f (p 0),hf.comp (realProjection 0).contDiff⟩
theorem time_profile_deriv(μ:Space)(f:ℝ→ℂ)(hf:ContDiff ℝ ∞ f):
 D μ (timeProfile f hf)=if μ=0 then timeProfile (deriv f) ((smooth_derivative hf)) else 0:=by
 ext p
 have J:=((hf.differentiable (by simp) (p 0)).hasFDerivAt.comp p (realProjection 0).hasFDerivAt)
 change fderiv ℝ (f ∘ realProjection 0) p (direction μ)=_
 rw [J.fderiv]
 change fderiv ℝ f (p 0) ((realProjection 0) (direction μ))=_
 by_cases h:μ=0
 · subst μ
   have U:(realProjection 0) (direction 0)=1:=by simp [realProjection,direction]
   rw [U,fderiv_apply_one_eq_deriv]
   simp [timeProfile]
 · have Z:(realProjection 0) (direction μ)=0:=by simp [realProjection,direction,Pi.single_apply,h]
   rw [Z,map_zero]
   simp [h]
def plane(k:ℝ):Smooth:=expS (const (Complex.I*(k:ℂ))*coord 1)
theorem plane_deriv(μ:Space)(k:ℝ):
 D μ (plane k)=if μ=1 then const (Complex.I*(k:ℂ))*plane k else 0:=by
 unfold plane D
 rw [actual_exp_deriv,continuum.leibniz,show continuum.partialD μ (const (Complex.I*(k:ℂ)))=0 from d_constant _ _,coord_deriv]
 split_ifs <;>simp_all <;>ring
def packetMode(f:ℝ→ℂ)(hf:ContDiff ℝ ∞ f)(k:ℝ):Smooth:=timeProfile f hf*plane k
def momentum(E k:ℝ):Smooth:=const (Complex.I*(k:ℂ))-const (Complex.I*(E:ℂ))*coord 0
theorem actual_charged_mode(E k:ℝ)(f:ℝ→ℂ)(hf:ContDiff ℝ ∞ f)(μ:Space):
 chargedD 1 (electricA E) μ (packetMode f hf k)=
   if μ=0 then packetMode (deriv f) (smooth_derivative hf) k else
   if μ=1 then momentum E k*packetMode f hf k else 0:=by
 have L(μ:Space)(u v:Smooth):D μ (u*v)=D μ u*v+u*D μ v:=continuum.leibniz μ u v
 unfold chargedD packetMode
 rw [L,time_profile_deriv,plane_deriv]
 fin_cases μ <;>simp [electricA,momentum,fullCharge,const_mul] <;>ring
theorem actual_momentum_spatial_deriv(E k:ℝ):D 1 (momentum E k)=0:=by
 unfold D momentum
 rw [map_sub,show continuum.partialD 1 (const (Complex.I*(k:ℂ)))=0 from d_constant _ _,continuum.leibniz,show continuum.partialD 1 (const (Complex.I*(E:ℂ)))=0 from d_constant _ _,coord_deriv]
 simp
theorem actual_charged_mode_twice(E k:ℝ)(f:ℝ→ℂ)(hf:ContDiff ℝ ∞ f)(μ:Space):
 chargedD 1 (electricA E) μ (chargedD 1 (electricA E) μ (packetMode f hf k))=
  if μ=0 then packetMode (deriv (deriv f)) (smooth_derivative (smooth_derivative hf)) k else
  if μ=1 then momentum E k^2*packetMode f hf k else 0:=by
 rw [actual_charged_mode]
 fin_cases μ
 · simpa using actual_charged_mode E k (deriv f) (smooth_derivative hf) 0
 · change chargedD 1 (electricA E) 1 (momentum E k*packetMode f hf k)=momentum E k^2*packetMode f hf k
   have L(u v:Smooth):chargedD 1 (electricA E) 1 (u*v)=
       D 1 u*v+u*chargedD 1 (electricA E) 1 v:=by
     unfold chargedD D;rw [continuum.leibniz];ring
   rw [L,actual_momentum_spatial_deriv,actual_charged_mode]
   simp
   ring
 · simp [chargedD,D,electricA]
 · simp [chargedD,D,electricA]
def scalarKG(M E:ℝ)(f:Smooth):Smooth:=
 -chargedD 1 (electricA E) 0 (chargedD 1 (electricA E) 0 f)+
 chargedD 1 (electricA E) 1 (chargedD 1 (electricA E) 1 f)+
 chargedD 1 (electricA E) 2 (chargedD 1 (electricA E) 2 f)+
 chargedD 1 (electricA E) 3 (chargedD 1 (electricA E) 3 f)-const ((M:ℂ)^2)*f
theorem actual_scalar_electric_KG(M E k:ℝ)(f:ℝ→ℂ)(hf:ContDiff ℝ ∞ f)(p:Point):
 (scalarKG M E (packetMode f hf k)).val p=
   -(deriv (deriv f) (p 0)+(((k-E*p 0)^2+M^2:ℝ):ℂ)*f (p 0))*(plane k).val p:=by
 unfold scalarKG
 simp only [actual_charged_mode_twice]
 simp only [show (1:Space)≠0 by decide,show (2:Space)≠0 by decide,show (2:Space)≠1 by decide,
  show (3:Space)≠0 by decide,show (3:Space)≠1 by decide,if_true,if_false,add_zero]
 change -(deriv (deriv f) (p 0)*(plane k).val p)+
   ((Complex.I*(k:ℂ)-Complex.I*(E:ℂ)*(p 0:ℂ))^2*(f (p 0)*(plane k).val p))-
   (M:ℂ)^2*(f (p 0)*(plane k).val p)=_
 push_cast
 rw [show Complex.I*(k:ℂ)-Complex.I*(E:ℂ)*(p 0:ℂ)=Complex.I*((k:ℂ)-(E:ℂ)*(p 0:ℂ)) by ring,mul_pow,Complex.I_sq]
 ring
#print axioms actual_relative_F
#print axioms actual_charged_mode_twice
#print axioms actual_scalar_electric_KG
end AdS5CFT4.Moduli.ElectricAnnulus

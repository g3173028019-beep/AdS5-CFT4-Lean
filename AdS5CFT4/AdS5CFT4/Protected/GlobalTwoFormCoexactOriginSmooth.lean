import AdS5CFT4.Protected.GlobalTwoFormCoexactOriginAxes
import AdS5CFT4.Protected.GlobalTwoFormCoexactEndpoint
import AdS5CFT4.Protected.GlobalTwoFormBoundaryGeometry
/-! The higher angular primary is a homogeneous quaternion
polynomial times the smooth original n=0 Cartesian tensor
seeds. This explicitly removes the apparent polar singularity
rather than inferring regularity from radial powers alone. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.CoexactOrigin
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GlobalTwoForm (amp amp_pair square_smooth norm_radius aScale bScale b_positive a_positive
 original_metric_identity sin_positive cos_positive)
open AdS5CFT4.Protected.GlobalTwoForm.Coexact (Y radial F G H)
open Quaternion Complex Finset Real
open scoped Quaternion RealInnerProductSpace

def polFactor(n:ℕ)(y:AdS4CFT3.OneLoop.Frame.H):ℂ:=
 (bCL 0 1 y)^n*((((Real.sqrt (1+Quaternion.normSq y))⁻¹)^n:ℝ):ℂ)
def axisWeight:Fin 3→ℂ:=![1,-I,0]

lemma pol_smooth(n:ℕ)(y:AdS4CFT3.OneLoop.Frame.H):ContDiffAt ℝ ⊤ (polFactor n) y:=by
 have J:0<1+Quaternion.normSq y:=by have Q:0≤Quaternion.normSq y:=Quaternion.normSq_nonneg;linarith
 have K:=(((square_smooth y).sqrt J.ne').inv (Real.sqrt_pos.mpr J).ne').pow n
 have C:=Complex.ofRealCLM.contDiff.contDiffAt.comp y K
 exact ((bCL 0 1).contDiff.contDiffAt.pow n).mul C

def higherTime(n m:ℕ)(y v:AdS4CFT3.OneLoop.Frame.H):ℂ:=
 polFactor n y*∑j,axisWeight j*(-I)*(cartTime j m y v:ℂ)
def higherSpace(n m:ℕ)(y v w:AdS4CFT3.OneLoop.Frame.H):ℂ:=
 polFactor n y*∑j,axisWeight j*(cartSpace j m y v w:ℂ)

theorem higher_time_smooth(n m:ℕ)(v y:AdS4CFT3.OneLoop.Frame.H):
 ContDiffAt ℝ ⊤ (fun y=>higherTime n m y v) y:=by
 unfold higherTime
 apply (pol_smooth n y).mul
 apply ContDiffAt.sum
 intro i _
 exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y (smooth_time i m v y))

theorem higher_space_smooth(n m:ℕ)(v w y:AdS4CFT3.OneLoop.Frame.H):
 ContDiffAt ℝ ⊤ (fun y=>higherSpace n m y v w) y:=by
 unfold higherSpace
 apply (pol_smooth n y).mul
 apply ContDiffAt.sum
 intro i _
 exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y (smooth_space i m v w y))

lemma pol_pullback(n:ℕ)(r:ℝ)(A:0 < r)(B:r < Real.pi/2)(q:AdS4CFT3.OneLoop.Frame.H)(hq:‖q‖=1):
 polFactor n (bScale r•q)=(Real.sin r:ℂ)^n*(bCL 0 1 q)^n:=by
 unfold polFactor
 rw [map_smul,norm_radius _ (b_positive r A B) q hq,←original_metric_identity r A B,
    Real.sqrt_sq (a_positive r A B).le]
 rw [Complex.real_smul,mul_pow,show (aScale r)⁻¹=Real.cos r by simp [aScale]]
 push_cast
 simp only [←Complex.ofReal_cos]
 have E:(bScale r:ℂ)*(Real.cos r:ℂ)=Real.sin r:=by
   unfold bScale;push_cast
   simp only [←Complex.ofReal_cos,←Complex.ofReal_sin]
   exact div_mul_cancel₀ _ (by exact_mod_cast (cos_positive r A B).ne')
 calc
   _ = ((bScale r:ℂ)*(Real.cos r:ℂ))^n*(bCL 0 1 q)^n:=by rw [mul_pow];ring
   _ = _:=by rw [E,Complex.ofReal_sin]

lemma Y_read(n:ℕ)(q:AdS4CFT3.OneLoop.Frame.H)(i:Fin 3):Y n q i=axisWeight i*(bCL 0 1 q)^n:=by
 simp [Y,AdS5CFT4.Protected.GiantFluct.positiveVec,AdS5CFT4.Protected.GiantFluct.seedOrbital,mode,axisWeight]

lemma rad_factor(n m:ℕ)(r:ℝ):
 AdS5CFT4.Protected.GlobalTwoForm.Coexact.radial (n+2) m r=(Real.sin r)^n*AdS5CFT4.Protected.GlobalTwoForm.hp m r:=by
 unfold AdS5CFT4.Protected.GlobalTwoForm.Coexact.radial AdS5CFT4.Protected.GlobalTwoForm.hp
 rw [pow_add];ring

lemma time_read(n m:ℕ)(r:ℝ)(A:0 < r)(B:r < Real.pi/2)(q:AdS4CFT3.OneLoop.Frame.H)(hq:‖q‖=1)(i:Fin 3):
 higherTime n m (bScale r•q) (bScale r•frame i q)=F (n+2) m r*Y n q i:=by
 unfold higherTime F
 rw [pol_pullback n r A B q hq,Y_read,rad_factor]
 simp_rw [time_pullback _ m _ q hq,amp_pair m r A B q hq]
 rw [sum_eq_single i]
 · simp
   push_cast;ring
 · intro j _ h; simp [Ne.symm h]
 · simp

lemma linear_left(a:Fin 3)(m:ℕ)(y v w:AdS4CFT3.OneLoop.Frame.H)(s:ℝ):
 cartSpace a m y (s•v) w=s*cartSpace a m y v w:=by
 have J:=dscale a s 1 v w
 have K:=scale a 1 s y v
 simp only [one_smul,one_mul,mul_one] at J K
 unfold cartSpace
 rw [J,K,real_inner_smul_right];ring

lemma radial_read(n m:ℕ)(r:ℝ)(A:0 < r)(B:r < Real.pi/2)(q:AdS4CFT3.OneLoop.Frame.H)(hq:‖q‖=1)(i:Fin 3):
 higherSpace n m (bScale r•q) (aScale r^2•q) (bScale r•frame i q)=G (n+2) m r*Y n q i:=by
 unfold higherSpace G
 rw [pol_pullback n r A B q hq,Y_read,rad_factor]
 simp_rw [linear_left,radial_pullback _ m _ (b_positive r A B) q hq]
 rw [original_metric_identity r A B]
 have J:∀a:Fin 3,(1+bScale r^2)*(-amp m (bScale r•q)*bScale r/(1+bScale r^2)*(if i=a then 1 else 0))=
   -AdS5CFT4.Protected.GlobalTwoForm.hp m r/bScale r*(if i=a then 1 else 0):=by
   intro a
   have K:=amp_pair m r A B q hq
   split_ifs <;>field_simp [(b_positive r A B).ne',show 1+bScale r^2≠0 by positivity] <;>try simp
   linear_combination K
 simp_rw [J]
 rw [sum_eq_single i]
 · simp
   push_cast;ring
 · intro a _ h;simp [Ne.symm h]
 · simp

lemma angular_read(n m:ℕ)(r:ℝ)(A:0 < r)(B:r < Real.pi/2)(q:AdS4CFT3.OneLoop.Frame.H)(hq:‖q‖=1)(i j:Fin 3):
 higherSpace n m (bScale r•q) (bScale r•frame i q) (bScale r•frame j q)=
 AdS5CFT4.Protected.GlobalTwoForm.Coexact.H (n+2) m r*(∑a:Fin 3,Y n q a*(eps i j a:ℂ)):=by
 unfold higherSpace AdS5CFT4.Protected.GlobalTwoForm.Coexact.H
 rw [pol_pullback n r A B q hq,rad_factor,mul_sum]
 simp_rw [angular_pullback _ m _ q hq,amp_pair m r A B q hq,Y_read,mul_sum,Complex.ofReal_mul]
 apply sum_congr rfl;intro a _
 push_cast;ring

#print axioms higher_time_smooth
#print axioms higher_space_smooth
#print axioms time_read
#print axioms radial_read
#print axioms angular_read
end AdS5CFT4.Protected.GlobalTwoForm.CoexactOrigin

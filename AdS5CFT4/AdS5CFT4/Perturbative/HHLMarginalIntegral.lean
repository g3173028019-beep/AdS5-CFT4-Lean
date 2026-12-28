import AdS5CFT4.Gauge.RCurrentDistribution
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Four-dimensional integrated marginal insertion at two heavy sites

Use the physical conformal shape d₁₂⁴/(d₁y⁴d₂y⁴), not two disconnected
model logarithms.  With a symmetric point-splitting cutoff on the ratio of
the two distances, a true 4d Kelvin change of variables proves the integral
is exactly 4π²L.  A contact or finite operator counterterm is not determined
by this universal log coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HHL
open AdS5CFT4.Protected.Witten EuclideanGeometry MeasureTheory Set Real
open AdS5CFT4.Gauge.RDistribution
abbrev invAt (a:E4):=inversion a 1

theorem kelvin_area (a:E4) (f:E4→ℝ) :
    (∫x:E4,f x)=∫x:E4,(1/dist x a^8)*f (invAt a x):=by
  have J (x:E4) : |(fderiv ℝ (invAt a) x).det|=1/(dist x a)^8:=by
    rw [invAt,fderiv_inversion]
    let U:Submodule ℝ E4:=(ℝ ∙ (x-a))ᗮ
    change |LinearMap.det (((1:ℝ)/dist x a)^2 • U.reflection.toLinearMap)|=_
    simp only [LinearMap.det_smul,U.det_reflection,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
      abs_of_nonneg (by positivity : 0≤1/dist x a),show Module.finrank ℝ E4=4 by simp [E4,E]];ring
  have I:invAt a '' ({a}ᶜ)=({a}ᶜ):=by
    ext x;constructor
    · rintro ⟨y,hy,rfl⟩;exact fun z=>hy ((inversion_eq_center one_ne_zero).mp z)
    · intro hx;exact ⟨invAt a x,fun z=>hx ((inversion_eq_center one_ne_zero).mp z),inversion_involutive a one_ne_zero x⟩
  have M:=integral_image_eq_integral_abs_det_fderiv_smul volume
    (s:=({a}ᶜ)) (f:=invAt a) (f':=fun x=>fderiv ℝ (invAt a) x) (measurableSet_singleton a).compl
    (fun x hx=>(hasFDerivAt_inversion (c:=a) (R:=1) (x:=x) hx).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective a one_ne_zero).injOn f
  simpa only [I,restrict_compl_singleton,J,smul_eq_mul] using M

theorem opposite_site {a b x:E4} (X:x≠a) (B:b≠a):
    dist (invAt a x) b=dist b a*dist x (invAt a b)/dist x a:=by
  have B':invAt a b≠a:=fun E=>B ((inversion_eq_center one_ne_zero).mp E)
  have HH:=dist_inversion_inversion X B' (1:ℝ)
  change dist (invAt a x) (invAt a (invAt a b))=1^2/(dist x a*dist (invAt a b) a)*dist x (invAt a b) at HH
  rw [show invAt a (invAt a b)=b from inversion_involutive a one_ne_zero b,
    show dist (invAt a b) a=1^2/dist b a from dist_inversion_center _ _ _,one_pow] at HH
  rw [HH];field_simp [(dist_pos.mpr X).ne',(dist_pos.mpr B).ne']

def cftShape (a b x:E4):=dist b a^4/(dist x a^4*dist x b^4)
def split (l u:ℝ) (a b x:E4) :=
  if dist x b/dist x a∈Ioc l u then cftShape a b x else 0

theorem cut_inverse {a b x:E4} (B:b≠a) (X:x≠a) (l u:ℝ):
    (1/dist x a^8)*split l u a b (invAt a x)=shell (l/dist b a) (u/dist b a) (dist x (invAt a b)):=by
  have D:=dist_pos.mpr B;have V:=dist_pos.mpr X
  have XX:dist (invAt a x) a=1/dist x a:=by simpa [invAt] using dist_inversion_center a x (1:ℝ)
  have YY:=opposite_site X B
  have F:dist (invAt a x) b/dist (invAt a x) a=dist b a*dist x (invAt a b):=by rw [XX,YY];field_simp [V.ne']
  have ifand:dist b a*dist x (invAt a b)∈Ioc l u ↔ dist x (invAt a b)∈Ioc (l/dist b a) (u/dist b a):=by
    simp only [mem_Ioc,div_lt_iff₀ D,le_div_iff₀ D,mul_comm (dist b a)]
  unfold split;simp only [F,ifand];unfold shell;split_ifs with Q
  · rw [indicator_of_mem Q,cftShape,XX,YY];field_simp [D.ne',V.ne'] <;> ring
  · rw [indicator_of_notMem Q,mul_zero]

theorem integrated_shape {a b:E4} (B:b≠a) {l u:ℝ} (L:0<l) (U:l≤u):
    (∫y:E4,split l u a b y)=2*π^2*log (u/l):=by
  rw [kelvin_area a]
  let d:=dist b a;let v:=invAt a b
  have D:0<d:=dist_pos.mpr B
  calc
    _=∫x:E4,shell (l/d) (u/d) ‖v-x‖:=by
      apply integral_congr_ae;filter_upwards [volume.ae_ne a] with x X
      change _=shell (l/d) (u/d) ‖invAt a b-x‖;rw [←dist_eq_norm,dist_comm (invAt a b)]
      exact cut_inverse B X l u
    _=∫x:E4,shell (l/d) (u/d) ‖x‖:=integral_sub_left_eq_self (fun x:E4=>shell (l/d) (u/d) ‖x‖) volume v
    _=_:=by rw [shell_area (div_pos L D) (div_le_div_of_nonneg_right U D.le)];congr 2;field_simp

theorem symmetric_log {a b:E4} (B:b≠a) {L:ℝ} (K:0≤L):
    (∫y:E4,split (exp (-L)) (exp L) a b y)=4*π^2*L:=by
  rw [integrated_shape B (exp_pos _) (exp_le_exp.mpr (by linarith)),←exp_sub,log_exp];ring

end AdS5CFT4.Perturbative.HHL
#print axioms AdS5CFT4.Perturbative.HHL.symmetric_log

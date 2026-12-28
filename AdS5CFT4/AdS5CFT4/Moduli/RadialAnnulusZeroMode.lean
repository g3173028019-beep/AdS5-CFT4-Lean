import AdS5CFT4.Moduli.RadialAnnulusVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Explicit actual zero tangential momentum interval solutions,
including the BF double-root case, with both wall fluxes. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real

def hv(nu a b A B s:ℝ):ℝ:=(A*sinh (nu*(b-s))+B*sinh (nu*(s-a)))/sinh (nu*(b-a))
def hd(nu a b A B s:ℝ):ℝ:=nu*(-A*cosh (nu*(b-s))+B*cosh (nu*(s-a)))/sinh (nu*(b-a))

theorem hv_jet(nu a b A B s:ℝ):HasDerivAt (hv nu a b A B) (hd nu a b A B s) s:=by
  have J:=(((((hasDerivAt_const s b).sub (hasDerivAt_id' s)).const_mul nu).sinh.const_mul A).fun_add
    ((((hasDerivAt_id' s).sub_const a).const_mul nu).sinh.const_mul B)).div_const (sinh (nu*(b-a)))
  convert J using 1
  · rfl
  · simp [hd]
    ring

theorem hd_jet(nu a b A B s:ℝ):
    HasDerivAt (hd nu a b A B) (potential nu 0 s*hv nu a b A B s) s:=by
  have J:=((((((hasDerivAt_const s b).sub (hasDerivAt_id' s)).const_mul nu).cosh.const_mul (-A)).fun_add
    ((((hasDerivAt_id' s).sub_const a).const_mul nu).cosh.const_mul B)).const_mul nu).div_const (sinh (nu*(b-a)))
  convert J using 1
  · rfl
  · simp [hv,potential]
    ring

def hyperSolution(nu a b A B:ℝ):Solution nu 0 where
  val:=hv nu a b A B
  d:=hd nu a b A B
  jet:=hv_jet nu a b A B
  dc:=continuous_iff_continuousAt.mpr (fun s=>(hd_jet nu a b A B s).continuousAt)
  second:=hd_jet nu a b A B

theorem hyper_endpoints {nu a b:ℝ}(np:0<nu)(ab:a<b)(A B:ℝ):
    hv nu a b A B a=A ∧ hv nu a b A B b=B:=by
  have h:sinh (nu*(b-a))≠0:=(sinh_pos_iff.mpr (mul_pos np (sub_pos.mpr ab))).ne'
  constructor <;> simp [hv,h]

def admittance(nu ell:ℝ):ℝ:=nu*cosh (nu*ell)/sinh (nu*ell)
def transfer(nu ell:ℝ):ℝ:=nu/sinh (nu*ell)

theorem exact_hyper_flux(nu a b A B:ℝ):
    -hd nu a b A B a=admittance nu (b-a)*A-transfer nu (b-a)*B ∧
      hd nu a b A B b=admittance nu (b-a)*B-transfer nu (b-a)*A:=by
  constructor <;> simp [hd,admittance,transfer] <;>ring

def affineV(a b A B s:ℝ):ℝ:=(A*(b-s)+B*(s-a))/(b-a)
def affineD(a b A B:ℝ):ℝ:=(B-A)/(b-a)

theorem affine_jet(a b A B s:ℝ):
    HasDerivAt (affineV a b A B) (affineD a b A B) s:=by
  convert ((((hasDerivAt_const s b).sub (hasDerivAt_id' s)).const_mul A).fun_add
    (((hasDerivAt_id' s).sub_const a).const_mul B)).div_const (b-a) using 1
  · rfl
  · simp [affineD]
    ring

def bfSolution(a b A B:ℝ):Solution 0 0 where
  val:=affineV a b A B
  d:=fun _=>affineD a b A B
  jet:=affine_jet a b A B
  dc:=continuous_const
  second:=fun s=>by simpa [potential] using hasDerivAt_const s (affineD a b A B)

theorem bf_endpoints {a b:ℝ}(ab:a<b)(A B:ℝ):
    affineV a b A B a=A ∧ affineV a b A B b=B:=by
  have h:(b-a)≠0:=(sub_pos.mpr ab).ne'
  constructor <;> unfold affineV <;> simp [h] <;> field_simp [h]

theorem exact_bf_flux(a b A B:ℝ):
    -affineD a b A B=(A-B)/(b-a) ∧ affineD a b A B=(B-A)/(b-a):=by
  unfold affineD
  constructor <;> ring

theorem hyper_action {nu a b:ℝ}(np:0<nu)(ab:a<b)(A B:ℝ):
    subtractedAction nu 0 a b (hyperSolution nu a b A B).toProfile=
      admittance nu (b-a)*(A^2+B^2)-2*transfer nu (b-a)*A*B:=by
  rw [actual_solution_boundary]
  change hv nu a b A B b*hd nu a b A B b-hv nu a b A B a*hd nu a b A B a=_
  obtain ⟨ha,hb⟩:=hyper_endpoints np ab A B
  obtain ⟨fa,fb⟩:=exact_hyper_flux nu a b A B
  rw [ha,hb,fb]
  linarith [congrArg (fun t:ℝ=>A*t) fa]

theorem bf_action {a b:ℝ}(ab:a<b)(A B:ℝ):
    subtractedAction 0 0 a b (bfSolution a b A B).toProfile=(B-A)^2/(b-a):=by
  rw [actual_solution_boundary]
  change affineV a b A B b*affineD a b A B-affineV a b A B a*affineD a b A B=_
  obtain ⟨ha,hb⟩:=bf_endpoints ab A B
  rw [ha,hb,affineD]
  ring

#print axioms hv_jet
#print axioms hd_jet
#print axioms hyper_action
#print axioms bf_action
end AdS5CFT4.Moduli.RadialAnnulus

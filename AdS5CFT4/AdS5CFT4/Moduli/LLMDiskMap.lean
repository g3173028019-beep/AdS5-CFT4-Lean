import AdS5CFT4.Moduli.LLMCircularGeometry
import AdS5CFT4.Perturbative.PenroseMetric

/-! The circular LLM metric is exactly the *same* global
AdS₅×S⁵ metric used in the string Penrose chart; the LLM plane
angle is shifted by global time. This is an identity of actual
bilinear metric coefficients, not a radius or symmetry comparison. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set Filter AdS5CFT4.Perturbative.Penrose
open scoped Topology
def radius(R ρ θ:ℝ):ℝ:=R*cosh ρ*cos θ
def height(R ρ θ:ℝ):ℝ:=R*sinh ρ*sin θ
def U(ρ:ℝ):ℝ:=sinh ρ^2
def T(θ:ℝ):ℝ:=sin θ^2
theorem disk_factors {R ρ θ:ℝ}(hR:0<R)(hρ:0<ρ)(hθ:0<θ)(piθ:θ<π):
    let r:=radius R ρ θ
    let y:=height R ρ θ
    disc R r y=R^2*(U ρ+T θ) ∧
    B R r y=R^2*(U ρ-T θ) ∧
    A R r y=R^2*(U ρ+T θ+2*cos θ^2) :=by
  dsimp only
  have s:0<sinh ρ:=Real.sinh_pos_iff.mpr hρ
  have t:=Real.sin_pos_of_pos_of_lt_pi hθ piθ
  have hyp:cosh ρ^2=1+sinh ρ^2:=by linarith [Real.cosh_sq_sub_sinh_sq ρ]
  have cs:cos θ^2=1-sin θ^2:=by linarith [Real.sin_sq_add_cos_sq θ]
  have bc:B R (radius R ρ θ) (height R ρ θ)=R^2*(U ρ-T θ):=by
    simp only [B,radius,height,U,T,mul_pow,hyp,cs];ring
  have ac:A R (radius R ρ θ) (height R ρ θ)=R^2*(U ρ+T θ+2*cos θ^2):=by
    simp only [A,radius,height,U,T,mul_pow,hyp,cs];ring
  refine ⟨?_,bc,ac⟩
  unfold disc;rw [bc]
  rw [show (R^2*(U ρ-T θ))^2+4*(height R ρ θ)^2*R^2=(R^2*(U ρ+T θ))^2 by unfold height U T;ring]
  exact sqrt_sq (by unfold U T;positivity)

def dr(R ρ θ p q:ℝ):ℝ:=R*(sinh ρ*cos θ*p-cosh ρ*sin θ*q)
def dy(R ρ θ p q:ℝ):ℝ:=R*(cosh ρ*sin θ*p+sinh ρ*cos θ*q)
theorem velocity (R:ℝ){p q:ℝ→ℝ}{t v w:ℝ}(a:HasDerivAt p v t)(b:HasDerivAt q w t):
    HasDerivAt (fun s↦radius R (p s) (q s)) (dr R (p t) (q t) v w) t ∧
    HasDerivAt (fun s↦height R (p s) (q s)) (dy R (p t) (q t) v w) t :=by
  constructor
  · apply ((a.cosh.const_mul R).fun_mul b.cos).congr_deriv; unfold dr;ring
  · apply ((a.sinh.const_mul R).fun_mul b.sin).congr_deriv;unfold dy;ring
def LLMmetric (R r y:ℝ)(v w:GlobalVel)(vr vy wr wy:ℝ):ℝ:=
  -hInv y (diskZ R r y)*(v.dt+diskV R r y*(v.dψ+v.dt))*(w.dt+diskV R r y*(w.dψ+w.dt))+
    (vr*wr+vy*wy+r^2*(v.dψ+v.dt)*(w.dψ+w.dt))/hInv y (diskZ R r y)+
    spherePlus y (diskZ R r y)*d4 v.dn w.dn+sphereMinus y (diskZ R r y)*d4 v.dk w.dk
theorem global_metric {L ρ θ:ℝ}(hL:0<L)(hρ:0<ρ)(hθ:0<θ)(piθ:θ<π/2)(v w:GlobalVel):
    let R:=L^2
    LLMmetric R (radius R ρ θ) (height R ρ θ) v w
      (dr R ρ θ v.dρ v.dθ) (dy R ρ θ v.dρ v.dθ)
      (dr R ρ θ w.dρ w.dθ) (dy R ρ θ w.dρ w.dθ)=global L ρ θ v w :=by
  let R:=L^2
  have rp:0<R:=sq_pos_of_pos hL
  have t:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have s:=Real.sinh_pos_iff.mpr hρ
  have hp:0<height R ρ θ:=by unfold height;positivity
  have pos:0<U ρ+T θ:=by unfold U T;positivity
  obtain ⟨di,bi,ai⟩:=disk_factors rp hρ hθ (by linarith [Real.pi_pos])
  obtain ⟨hi,plus,minus⟩:=warp_disk rp hp (radius R ρ θ)
  have vphi:diskV R (radius R ρ θ) (height R ρ θ)=cos θ^2/(U ρ+T θ):=by
    rw [diskV,di,ai];field_simp;ring
  change LLMmetric R _ _ _ _ _ _ _ _=_
  unfold LLMmetric;rw [hi,plus,minus,vphi,di,bi]
  have sphereh:cos θ^2=1-T θ:=by unfold T;linarith [Real.sin_sq_add_cos_sq θ]
  have ah:cosh ρ^2=1+U ρ:=by unfold U;linarith [Real.cosh_sq_sub_sinh_sq ρ]
  have radial(p q u z:ℝ):
      dr R ρ θ p q*dr R ρ θ u z+dy R ρ θ p q*dy R ρ θ u z=
      R^2*(U ρ+T θ)*(p*u+q*z):=by
    unfold dr dy;ring_nf; simp only [sphereh,ah,U,T];ring
  rw [radial];unfold radius global;rw [mul_pow,mul_pow,sphereh,ah]
  change _=R*_; field_simp; simp only [R, U, T]; ring

#print axioms global_metric
end AdS5CFT4.Moduli.LLM

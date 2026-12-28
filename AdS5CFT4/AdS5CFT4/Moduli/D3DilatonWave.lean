import AdS5CFT4.Moduli.D3MulticenterBianchi
import AdS5CFT4.Moduli.D3PolarMagneticFrame
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Ten-dimensional minimally coupled axiodilaton fluctuation at zero
worldvolume spatial momentum. In an oriented radial/angular frame the
four parallel warp factors, radial factor and five sphere factors give
the r⁵√H scalar density. Thus the radial kinetic term does not depend
on H, whereas the time-derivative term carries the full 1+L⁴/r⁴. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb
open Real Matrix
open scoped BigOperators
def Hfull (L r:ℝ):ℝ:=1+L^4/r^4
def diagEntry (H r:ℝ)(i:Fin 10):ℝ:=
  if i=0 then -(sqrt H)⁻¹ else if i.val<4 then (sqrt H)⁻¹ else if i.val=4 then sqrt H else sqrt H*r^2
def radialMetric(H r:ℝ):Matrix (Fin 10) (Fin 10) ℝ:=diagonal (diagEntry H r)
def volumeRadial(H r:ℝ):=sqrt |(radialMetric H r).det|
theorem metric_density {H r:ℝ} (h:0<H)(hr:0<r):
    (radialMetric H r).det= -H*r^10 ∧ volumeRadial H r=r^5*sqrt H :=by
  have nz:(sqrt H)≠0:=(sqrt_pos.mpr h).ne'
  have d:(radialMetric H r).det= -H*r^10:=by
    rw [radialMetric,Matrix.det_diagonal];simp [Fin.prod_univ_succ,diagEntry]
    calc
      _ = (sqrt H)^2*r^10:=by field_simp <;>ring
      _ = _ :=by rw [Real.sq_sqrt h.le]
  refine ⟨d,?_⟩;rw [volumeRadial,d,abs_mul,abs_neg,abs_of_pos h,abs_of_nonneg (pow_nonneg hr.le _),
    sqrt_mul h.le,show r^10=(r^5)^2 by ring,sqrt_sq (pow_nonneg hr.le _)];ring

theorem kinetic_weights {H r:ℝ}(h:0<H)(hr:0<r):
    volumeRadial H r*(diagEntry H r 4)⁻¹=r^5 ∧ volumeRadial H r*(diagEntry H r 0)⁻¹= -H*r^5 :=by
  rw [(metric_density h hr).2]; norm_num [diagEntry]
  have nz:(sqrt H)≠0:=(sqrt_pos.mpr h).ne'
  constructor
  · field_simp
  · calc
      _ = (sqrt H)^2*r^5:=by ring
      _ = _ :=by rw [Real.sq_sqrt h.le]

def residual (L ω:ℝ)(φ:ℝ→ℂ)(r:ℝ):ℂ:=
  deriv (fun y:ℝ↦(y:ℂ)^5*deriv φ y) r+
  (ω:ℂ)^2*(Hfull L r:ℂ)*(r:ℂ)^5*φ r
def rhoRes (a x:ℝ)(u du ddu:ℂ):ℂ:=
  (x:ℂ)^2*ddu+5*(x:ℂ)*du+((x:ℂ)^2+(a:ℂ)^4/(x:ℂ)^2)*u
theorem rho_wave {φ dφ:ℝ→ℂ}{r ω:ℝ}(hr:0<r)(w:0<ω)(L:ℝ)
    (df:∀x,HasDerivAt φ (dφ x) x)(dd:ℂ)(hdd:HasDerivAt dφ dd (ω*r)):
    residual L ω (fun R↦φ (ω*R)) r=
      (r:ℂ)^3*rhoRes (ω*L) (ω*r) (φ (ω*r)) (dφ (ω*r)) dd :=by
  have dz(x:ℝ):HasDerivAt (fun R:ℝ↦ω*R) ω x:=by simpa using (hasDerivAt_id x).const_mul ω
  have one:deriv (fun R:ℝ↦φ (ω*R))=fun R↦(ω:ℂ)*dφ (ω*R):=by
    funext R;simpa [Function.comp_def,Complex.real_smul] using ((df _).scomp R (dz R)).deriv
  have d2:HasDerivAt (fun R:ℝ↦(ω:ℂ)*dφ (ω*R)) ((ω:ℂ)^2*dd) r :=by
    convert ((hdd.scomp r (dz r)).const_mul (ω:ℂ)) using 1 <;> simp [Function.comp_def,Complex.real_smul] <;>ring
  have dr:=((hasDerivAt_id r).fun_pow 5).ofReal_comp
  have slope:HasDerivAt (fun y:ℝ↦(y:ℂ)^5) (5*(r:ℂ)^4) r :=by simpa using dr
  rw [residual,one,(slope.fun_mul d2).deriv]
  have nr:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have nw:(ω:ℂ)≠0:=by exact_mod_cast w.ne'
  simp only [rhoRes,Hfull,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_mul];field_simp <;>ring

#print axioms kinetic_weights
#print axioms rho_wave
end AdS5CFT4.Moduli.Absorb

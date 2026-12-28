import AdS5CFT4.Moduli.D3JostFlux

/-! The low-frequency absorption probability of the actual coincident
D3 full-warp s-wave, with *no* assumed Jost coefficient, overlap
expansion, or frequency continuity. The exact phase is fixed by the
outgoing condition at flat infinity and the horizon by Kelvin
inversion, both measured with the original radial flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter
open scoped Topology
def field (a x:ℝ):ℂ:= (family a).g x/(x:ℂ)^4
def slope (a x:ℝ):ℂ:= (family a).v x/(x:ℂ)^4-4*(family a).g x/(x:ℂ)^5
theorem physical_field (a:ℝ){x:ℝ}(hx:0<x):HasDerivAt (field a) (slope a x) x :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  have p:HasDerivAt (fun y:ℝ↦(y:ℂ)^4) (4*(x:ℂ)^3) x:=by simpa using ((hasDerivAt_id x).fun_pow 4).ofReal_comp
  apply (((family a).d x hx).div p (pow_ne_zero 4 nx)).congr_deriv;unfold slope;field_simp <;>ring
theorem physical_curv (a:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (slope a) (-5/(x:ℂ)*slope a x-(Near.V a x:ℂ)*field a x) x :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  have p(k:ℕ):HasDerivAt (fun y:ℝ↦(y:ℂ)^k) ((k:ℂ)*(x:ℂ)^(k-1)) x :=
    by simpa using ((hasDerivAt_id x).fun_pow k).ofReal_comp
  have d:=((family a).dd x hx).div (p 4) (pow_ne_zero 4 nx)
  have e:=(((family a).d x hx).const_mul 4).div (p 5) (pow_ne_zero 5 nx)
  apply (d.fun_sub e).congr_deriv;unfold slope field;norm_num;field_simp;ring
theorem original_wave(a:ℝ){x:ℝ}(hx:0<x):
    rhoRes a x (field a x) (deriv (field a) x) (deriv (slope a) x)=0 :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  rw [(physical_field a hx).deriv,(physical_curv a hx).deriv];unfold rhoRes Near.V;push_cast;field_simp <;>ring
theorem absolute_current(a:ℝ){x:ℝ}(hx:0<x):
    W x (star (field a x)) (star (slope a x)) (field a x) (slope a x)=2*I :=by
  have ch:=(fluxes (family a) (family a) (physical_outgoing a) (physical_outgoing a) hx).2
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  rw [←ch]
  simp [W,Near.scaledW,Near.cc,field,slope,Complex.star_def];field_simp <;> ring

def prob(a:ℝ):ℝ:=absorption a (field a a) (slope a a)
theorem absorption_probability:
    Tendsto (fun a:ℝ↦prob a/a^8) (𝓝[>] 0) (𝓝 (π^2/256)) :=by
  obtain ⟨baseg,basev⟩:=fixed_data
  have eq:=same_outgoing (family 0) Jost.freeData (physical_outgoing 0) reference_outgoing
    (x:=1) (by norm_num)
  rw [eq.1] at baseg;rw [eq.2] at basev
  apply Near.d3_probability family Jost.freeData (fun a:ℝ↦field a a) (fun a:ℝ↦slope a a) _ _ baseg basev Jost.free_origin
  · intro a ha;have nz:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
    dsimp [field];field_simp
  · intro a ha;have nz:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
    dsimp [field,slope];field_simp <;> ring

#print axioms original_wave
#print axioms absolute_current
#print axioms absorption_probability
end AdS5CFT4.Moduli.Absorb.Outer

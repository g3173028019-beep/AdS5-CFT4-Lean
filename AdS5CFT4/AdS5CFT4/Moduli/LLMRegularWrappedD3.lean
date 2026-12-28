import Mathlib
/-! Arbitrary regular LLM black (e=+1)/white (e=−1) open patch.
LLM hep-th/0409174v2 Eq2.5; noncollapsed tilde/ordinary S³.
Selected wrapped D3 at y=0, no worldvolume gauge. Measured opposite
color A and derivative jets supplied separately; finite V on patch
is regular LLM metric input. Positive-height RR Hodge and relative
probe orientation from LLM flux (physical coefficient 4). -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.RegularProbe
open Real Filter Set
open scoped Topology

def localZ(e:ℝ)(A:ℝ→ℝ)(y:ℝ):ℝ:= -e/2+e*y^2*A y
def radiusSq(e:ℝ)(A:ℝ→ℝ)(y:ℝ):ℝ:=sqrt (y^2*(1-2*e*localZ e A y)/(1+2*e*localZ e A y))
def regularQ(A:ℝ→ℝ)(y:ℝ):ℝ:=sqrt ((1-y^2*A y)/A y)
def source(e:ℝ)(A:ℝ→ℝ)(y:ℝ):ℝ:=(localZ e A y-e/2)/y^2
def hatCurl(e:ℝ)(A:ℝ→ℝ)(y:ℝ):ℝ:= -y^3/4*deriv (source e A) y

theorem actual_radius {e y:ℝ}(he:e=1∨e= -1)(hy:0<y)(A:ℝ→ℝ)(hA:A y≠0):
    radiusSq e A y=regularQ A y:=by
  have u:1-2*e*localZ e A y=2*(1-y^2*A y):=by rcases he with h|h <;> rw [h] <;> unfold localZ <;> ring
  have v:1+2*e*localZ e A y=2*y^2*A y:=by rcases he with h|h <;> rw [h] <;> unfold localZ <;> ring
  unfold radiusSq regularQ
  rw [u,v]
  congr 1
  field_simp [hy.ne',hA] <;> ring

theorem actual_cap {e:ℝ}(he:e=1∨e= -1)(A:ℝ→ℝ)(C:ContinuousAt A 0)(p:0<A 0):
    Tendsto (radiusSq e A) (𝓝[>]0) (𝓝 (sqrt (1/A 0))):=by
  have R:ContinuousAt (regularQ A) 0:=by
    unfold regularQ
    exact ((continuousAt_const.sub ((continuousAt_id.pow 2).mul C)).div C p.ne').sqrt
  have E:Tendsto (regularQ A) (𝓝[>]0) (𝓝 (sqrt (1/A 0))):=by
    simpa [regularQ] using R.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P:∀ᶠ y in 𝓝[>] (0:ℝ),0<A y:=nhdsWithin_le_nhds (continuousAt_const.eventually_lt C p)
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),P] with y hy hAy
  exact (actual_radius he hy A hAy.ne').symm

theorem actual_source_jet {e y d:ℝ}(hy:0<y){A:ℝ→ℝ}(h:HasDerivAt A d y):
    HasDerivAt (source e A) (e*d+2*e/y^3) y:=by
  have J:= (h.const_mul e).sub ((hasDerivAt_const y e).div ((hasDerivAt_id y).pow 2) (pow_ne_zero _ hy.ne'))
  have K:HasDerivAt (fun t=>e*A t-e/t^2) (e*d+2*e/y^3) y:=by
    apply J.congr_deriv
    simp only [Pi.pow_apply,id_eq,zero_mul,zero_sub,Nat.cast_ofNat,pow_one]
    field_simp [hy.ne'] <;> ring
  apply K.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  unfold source localZ
  field_simp [(show 0<t from ht).ne'] <;> ring

theorem actual_RR_flux {e y d:ℝ}(hy:0<y){A:ℝ→ℝ}(h:HasDerivAt A d y):
    hatCurl e A y= -e/2-e*y^3*d/4:=by
  rw [hatCurl,(actual_source_jet hy h).deriv]
  field_simp [hy.ne'] <;> ring

theorem actual_plane_RR(e:ℝ)(A D:ℝ→ℝ)(h:∀y>0,HasDerivAt A (D y) y)
    (d0:Tendsto D (𝓝[>]0) (𝓝 0)):
    Tendsto (hatCurl e A) (𝓝[>]0) (𝓝 (-e/2)):=by
  have Y:Tendsto (fun y:ℝ=>y) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P := (((Y.pow 3).const_mul e).mul d0).div_const 4
  have U := (show Tendsto (fun _:ℝ=> -e/2) (𝓝[>]0) (𝓝 (-e/2)) from tendsto_const_nhds).sub P
  apply (show Tendsto (fun y:ℝ=> -e/2-e*y^3*D y/4) _ (𝓝 (-e/2)) by simpa using U).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  exact (actual_RR_flux hy (h y hy)).symm

def sigma(q b s ε:ℝ):ℝ:=(1+ε*b)^2-ε^2*s/q^2
def worldGram(q b s ε:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=Matrix.diagonal ![-q*(1+ε*b)^2+ε^2*s/q,q,q,q]
def bare(T q b s ε:ℝ):ℝ:=T*(q^2*(1+ε*b)-sqrt (-(worldGram q b s ε).det))
def den(q b s ε:ℝ):ℝ:=1+ε*b+sqrt (sigma q b s ε)

theorem actual_DBIdet {q:ℝ}(hq:0<q)(b s ε:ℝ):
    -(worldGram q b s ε).det=q^4*sigma q b s ε:=by
  rw [worldGram,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ,sigma]
  field_simp [hq.ne'] <;> ring

theorem actual_bare {q:ℝ}(hq:0<q)(T b s ε:ℝ):
    bare T q b s ε=T*q^2*(1+ε*b-sqrt (sigma q b s ε)):=by
  rw [bare,actual_DBIdet hq,Real.sqrt_mul (by positivity:q^4≥0),show q^4=(q^2)^2 by ring,Real.sqrt_sq (sq_nonneg q)]
  ring

theorem actual_kinetic {q:ℝ}(hq:0<q)(T b s:ℝ):
    Tendsto (fun ε=>bare T q b s ε/ε^2) (𝓝[≠]0) (𝓝 (T*s/2)):=by
  have C:ContinuousAt (sigma q b s) 0:=by unfold sigma;fun_prop
  have C0:sigma q b s 0=1:=by simp [sigma]
  have D:ContinuousAt (den q b s) 0:=by unfold den;exact (by fun_prop : ContinuousAt (fun ε:ℝ=>1+ε*b) 0).add C.sqrt
  have D0:den q b s 0=2:=by norm_num [den,C0]
  have J:ContinuousAt (fun ε=>T*s/den q b s ε) 0:=continuousAt_const.div D (by change den q b s 0≠0;rw [D0];norm_num)
  have S:∀ᶠ ε in 𝓝[≠](0:ℝ),0<sigma q b s ε:=nhdsWithin_le_nhds (continuousAt_const.eventually_lt C (by rw [C0];norm_num))
  have P:∀ᶠ ε in 𝓝[≠](0:ℝ),0<den q b s ε:=nhdsWithin_le_nhds (continuousAt_const.eventually_lt D (by rw [D0];norm_num))
  have F:Tendsto (fun ε=>T*s/den q b s ε) (𝓝[≠]0) (𝓝 (T*s/2)):=by simpa [D0] using J.continuousWithinAt.tendsto
  apply F.congr'
  filter_upwards [S,P,self_mem_nhdsWithin (s:={0}ᶜ)] with ε hS hP hε
  have ne:ε≠0:=hε
  rw [actual_bare hq]
  have H:(1+ε*b-sqrt (sigma q b s ε))*den q b s ε=ε^2*s/q^2:=by
    unfold den
    rw [show (1+ε*b-sqrt (sigma q b s ε))*(1+ε*b+sqrt (sigma q b s ε))=(1+ε*b)^2-(sqrt (sigma q b s ε))^2 by ring,sq_sqrt hS.le]
    unfold sigma
    ring
  have L:1+ε*b-sqrt (sigma q b s ε)=(ε^2*s/q^2)/den q b s ε:=(eq_div_iff hP.ne').mpr H
  rw [L]
  field_simp [hq.ne',ne,hP.ne'] <;> ring

def tension(gs alpha:ℝ):ℝ:=1/(4*π*gs*alpha^2)
def cellHbar(gs alpha:ℝ):ℝ:=2*π*gs*alpha^2
/-- Probe WZ one-form = −4T Bhat; hence dA = −4T dBhat. -/
theorem actual_Berry {gs alpha:ℝ}(g:0<gs)(a:0<alpha)(e:ℝ)(A D:ℝ→ℝ)
    (h:∀y>0,HasDerivAt A (D y) y)(d0:Tendsto D (𝓝[>]0) (𝓝 0)):
    Tendsto (fun y=> -4*tension gs alpha*hatCurl e A y) (𝓝[>]0) (𝓝 (e/cellHbar gs alpha)):=by
  have H: (-4*tension gs alpha)*(-e/2)=e/cellHbar gs alpha:=by
    unfold tension cellHbar
    field_simp [pi_ne_zero,g.ne',a.ne'] <;> ring
  rw [←H]
  exact (actual_plane_RR e A D h d0).const_mul _
/-- Actual quadratic L fixed by DBI and physical WZ in symmetric gauge. -/
def localL(T e x1 x2 v1 v2:ℝ):ℝ:=T/2*(v1^2+v2^2)+e*T*(x1*v2-x2*v1)
theorem actual_cyclotron {T:ℝ}(hp:0<T)(e x1 x2 v1 v2 a1 a2:ℝ)
    (EL1:T*a1-e*T*v2=e*T*v2)(EL2:T*a2+e*T*v1= -e*T*v1):
    a1=2*e*v2∧a2= -2*e*v1:=by
  constructor
  · apply (mul_left_cancel₀ hp.ne' : T*a1=T*(2*e*v2) → _)
    linear_combination EL1
  · apply (mul_left_cancel₀ hp.ne' : T*a2=T*(-2*e*v1) → _)
    linear_combination EL2
#print axioms actual_radius
#print axioms actual_cap
#print axioms actual_RR_flux
#print axioms actual_kinetic
#print axioms actual_Berry
#print axioms actual_cyclotron
end AdS5CFT4.Moduli.LLM.RegularProbe

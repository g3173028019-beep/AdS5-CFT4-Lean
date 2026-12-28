import AdS5CFT4.Moduli.LLMSuperstarMap
import AdS5CFT4.Moduli.SphereSTUOneGeometry
/-! Actual bilinear metric equality of one-charge BPS uplift and
uniform gray LLM disk. The angle orientation is φ_LLM=t−φ,
matching the canonical sign A=H⁻¹−1. This equality includes the
nontrivial temporal/angular mixing and actual radial metric
pullback; not merely matching the two S³ radii. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Superstar
open Real
open scoped BigOperators

structure Vel where
  dt:ℝ
  dr:ℝ
  dθ:ℝ
  dφ:ℝ
  dn:Fin 4→ℝ
  dk:Fin 4→ℝ
def dot4(v w:Fin 4→ℝ):ℝ:=∑i:Fin 4,v i*w i
def gaugeBPS(q r:ℝ):ℝ:= -q/(r^2+q)
def dphi(v:Vel):ℝ:=v.dt-v.dφ
def llm(q r θ:ℝ)(v w:Vel):ℝ:=
  let ρ:=planeR q r θ
  let y:=yCoord r θ
  let z:=greyZ q ρ y
  let a:=greyV q ρ y
  (-hInv y z)*(v.dt+a*dphi v)*(w.dt+a*dphi w)+
    (dPlaneR q r θ v.dr v.dθ*dPlaneR q r θ w.dr w.dθ+
       dY r θ v.dr v.dθ*dY r θ w.dr w.dθ+ρ^2*dphi v*dphi w)/hInv y z+
    spherePlus y z*dot4 v.dn w.dn+sphereMinus y z*dot4 v.dk w.dk

def reduced(q r θ:ℝ)(v w:Vel):ℝ:=
  let H:=SphereSTUOne.H q r
  W q r θ*(-F q r/H*v.dt*w.dt+v.dr*w.dr/F q r+
    r^2*dot4 v.dn w.dn+v.dθ*w.dθ)+
    H*CSq θ/W q r θ*(v.dφ+gaugeBPS q r*v.dt)*(w.dφ+gaugeBPS q r*w.dt)+
    T θ/W q r θ*dot4 v.dk w.dk

def delta(q r θ:ℝ):ℝ:=
  SphereSTUOne.X q r 0*CSq θ+SphereSTUOne.X q r 1*T θ
def baseMetric(q r:ℝ)(v w:Vel):ℝ:=
  SphereSTUOne.timeCoeff 1 0 q r*v.dt*w.dt+
    SphereSTUOne.radialCoeff 1 0 q r*v.dr*w.dr+
    SphereSTUOne.radiusSq q r*dot4 v.dn w.dn
def internal1(q r θ:ℝ)(v w:Vel):ℝ:=
   T θ*v.dθ*w.dθ+CSq θ*(v.dφ+gaugeBPS q r*v.dt)*(w.dφ+gaugeBPS q r*w.dt)
def internal23(θ:ℝ)(v w:Vel):ℝ:=
   CSq θ*v.dθ*w.dθ+T θ*dot4 v.dk w.dk
/-- Original ten-dimensional STU ansatz, explicitly evaluated
on the μ₁=cosθ plane and remaining S³ direction µ₂,µ₃. -/
def original(q r θ:ℝ)(v w:Vel):ℝ:=
  sqrt (delta q r θ)*baseMetric q r v w+
  (SphereSTUOne.X q r 0)⁻¹/sqrt (delta q r θ)*internal1 q r θ v w+
  (SphereSTUOne.X q r 1)⁻¹/sqrt (delta q r θ)*internal23 θ v w

theorem f_actual(q r:ℝ):SphereSTUOne.f 1 0 q r=F q r:=by simp [SphereSTUOne.f,F];ring
theorem delta_actual{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):
    delta q r θ=D q r θ/SphereSTUOne.R q r^4:=by
  have E:=SphereSTUOne.R_six Q P
  have H:=show CSq θ+SphereSTUOne.H q r*T θ=D q r θ by
    rw [show CSq θ=1-T θ by linarith [TC θ]]
    unfold SphereSTUOne.H D
    ring
  unfold delta SphereSTUOne.X
  simp
  calc
    _=(CSq θ+SphereSTUOne.R q r^6*T θ)/SphereSTUOne.R q r^4:=by
      field_simp [(SphereSTUOne.R_pos q r).ne'] <;>ring
    _=_:=by rw [E,H]

theorem delta_root{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):
    sqrt (delta q r θ)=W q r θ/SphereSTUOne.R q r^2:=by
  rw [delta_actual Q P θ,sqrt_div (Dpos Q P θ).le,show SphereSTUOne.R q r^4=(SphereSTUOne.R q r^2)^2 by ring,
    sqrt_sq (pow_nonneg (SphereSTUOne.R_pos q r).le 2)]
  rfl
theorem metric_original{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ)(v w:Vel):original q r θ v w=reduced q r θ v w:=by
  have R:=SphereSTUOne.R_pos q r
  have Hp:=SphereSTUOne.H_pos Q P
  have Fp:=Fpos Q r
  have Wp:=Wpos Q P θ
  have E:=SphereSTUOne.R_six Q P
  have HH:CSq θ+SphereSTUOne.H q r*T θ=D q r θ:=by
    rw [show CSq θ=1-T θ by linarith [TC θ]]
    unfold SphereSTUOne.H D;ring
  unfold original reduced
  rw [delta_root Q P θ]
  unfold baseMetric internal1 internal23 SphereSTUOne.timeCoeff SphereSTUOne.radialCoeff SphereSTUOne.radiusSq SphereSTUOne.X
  simp only [f_actual,if_true,if_false,Fin.reduceEq,one_div,inv_inv]
  -- Replace the individual original warp coefficients before
  -- any coordinate substitutions; preserves independent velocities.
  have e6:SphereSTUOne.R q r^2*SphereSTUOne.R q r^4=SphereSTUOne.H q r:=by rw [←E];ring
  have k1:W q r θ/SphereSTUOne.R q r^2*(-F q r/SphereSTUOne.R q r^4)= -W q r θ*F q r/SphereSTUOne.H q r:=by
    rw [←e6];field_simp [R.ne'] <;>ring
  have k2:W q r θ/SphereSTUOne.R q r^2*(SphereSTUOne.R q r^2/F q r)=W q r θ/F q r:=by field_simp [R.ne'] <;>ring
  have k3:W q r θ/SphereSTUOne.R q r^2*(SphereSTUOne.R q r^2*r^2)=W q r θ*r^2:=by field_simp [R.ne'] <;>ring
  have k4:SphereSTUOne.R q r^4/(W q r θ/SphereSTUOne.R q r^2)=SphereSTUOne.H q r/W q r θ:=by
    rw [←e6];field_simp [R.ne',Wp.ne'] <;>ring
  have k5:(SphereSTUOne.R q r^2)⁻¹/(W q r θ/SphereSTUOne.R q r^2)=1/W q r θ:=by field_simp [R.ne',Wp.ne'] <;>ring
  have k6:SphereSTUOne.H q r/W q r θ*T θ+1/W q r θ*CSq θ=W q r θ:=by
    field_simp [Wp.ne']
    rw [Wsq Q P θ]
    linarith [HH]
  calc
    _=(W q r θ/SphereSTUOne.R q r^2*(-F q r/SphereSTUOne.R q r^4))*v.dt*w.dt+
      (W q r θ/SphereSTUOne.R q r^2*(SphereSTUOne.R q r^2/F q r))*v.dr*w.dr+
      (W q r θ/SphereSTUOne.R q r^2*(SphereSTUOne.R q r^2*r^2))*dot4 v.dn w.dn+
      SphereSTUOne.R q r^4/(W q r θ/SphereSTUOne.R q r^2)*
        (T θ*v.dθ*w.dθ+CSq θ*(v.dφ+gaugeBPS q r*v.dt)*(w.dφ+gaugeBPS q r*w.dt))+
      (SphereSTUOne.R q r^2)⁻¹/(W q r θ/SphereSTUOne.R q r^2)*
        (CSq θ*v.dθ*w.dθ+T θ*dot4 v.dk w.dk):=by ring
    _=_:=by
      rw [k1,k2,k3,k4,k5]
      linear_combination v.dθ*w.dθ*k6

theorem llm_matches_reduced{q r θ:ℝ}(Q:0≤q)(P:0<r)(θ0:0<θ)(θ1:θ<Real.pi/2)(v w:Vel):
    llm q r θ v w=reduced q r θ v w:=by
  have Sp:=Spos Q P θ
  have Wp:=Wpos Q P θ
  have Hp:=SphereSTUOne.H_pos Q P
  have Fp:=Fpos Q r
  have Bp:0<r^2+q:=by positivity
  obtain ⟨A,B,C0⟩:=actual_warps Q P θ0 θ1
  have V:greyV q (planeR q r θ) (yCoord r θ)=CSq θ/S q r θ:=(gray_factors Q P θ).2.2
  have R2:planeR q r θ^2=F q r*CSq θ:=by unfold planeR CSq;rw [mul_pow,sq_sqrt Fp.le]
  let hh:=S q r θ/W q r θ
  let vv:=CSq θ/S q r θ
  let rr:=F q r*CSq θ
  let H:=SphereSTUOne.H q r
  let gg:=gaugeBPS q r
  have H0:0<hh:=div_pos Sp Wp
  have Kφ:rr/hh-hh*vv^2=H*CSq θ/W q r θ:=by
    dsimp [rr,hh,vv,H]
    field_simp [Sp.ne',Wp.ne',P.ne']
    ring_nf
    rw [Wsq Q P θ,show CSq θ=1-T θ by linarith [TC θ]]
    unfold F S D SphereSTUOne.H
    field_simp [P.ne'] <;>ring
  have Ktφ:hh*vv-(rr/hh-hh*vv^2)=H*CSq θ/W q r θ*gg:=by
    rw [Kφ]
    dsimp [hh,vv,H,gg]
    unfold SphereSTUOne.H gaugeBPS
    field_simp [Sp.ne',Wp.ne',P.ne',Bp.ne'] <;>ring
  have Ktt:rr/hh-hh*vv^2-hh*(1+2*vv)=
      -W q r θ*F q r/H+H*CSq θ/W q r θ*gg^2:=by
    rw [Kφ]
    dsimp [hh,vv,H,gg]
    field_simp [Sp.ne',Wp.ne',Hp.ne',Bp.ne',P.ne']
    ring_nf
    rw [Wsq Q P θ,show CSq θ=1-T θ by linarith [TC θ]]
    unfold F S D SphereSTUOne.H gaugeBPS
    field_simp [P.ne',Bp.ne'] <;>ring
  unfold llm
  dsimp only
  rw [A,B,C0,V,R2,radial_pullback Q]
  change -hh*(v.dt+vv*dphi v)*(w.dt+vv*dphi w)+
    (S q r θ*(v.dr*w.dr/F q r+v.dθ*w.dθ)+rr*dphi v*dphi w)/hh+
    r^2*W q r θ*dot4 v.dn w.dn+T θ/W q r θ*dot4 v.dk w.dk=_
  have radial:S q r θ*(v.dr*w.dr/F q r+v.dθ*w.dθ)/hh=
      W q r θ*(v.dr*w.dr/F q r+v.dθ*w.dθ):=by
    dsimp [hh]
    field_simp [Sp.ne',Wp.ne'] <;>ring
  calc
    _=(rr/hh-hh*vv^2-hh*(1+2*vv))*v.dt*w.dt+
      (hh*vv-(rr/hh-hh*vv^2))*(v.dt*w.dφ+v.dφ*w.dt)+
      (rr/hh-hh*vv^2)*v.dφ*w.dφ+
      S q r θ*(v.dr*w.dr/F q r+v.dθ*w.dθ)/hh+
      r^2*W q r θ*dot4 v.dn w.dn+T θ/W q r θ*dot4 v.dk w.dk:=by unfold dphi;ring
    _=_:=by
      rw [Ktt,Ktφ,Kφ,radial]
      unfold reduced
      change _=W q r θ*(-F q r/H*v.dt*w.dt+v.dr*w.dr/F q r+r^2*dot4 v.dn w.dn+v.dθ*w.dθ)+
        H*CSq θ/W q r θ*(v.dφ+gg*v.dt)*(w.dφ+gg*w.dt)+T θ/W q r θ*dot4 v.dk w.dk
      ring

theorem superstar_metric{q r θ:ℝ}(Q:0≤q)(P:0<r)(θ0:0<θ)(θ1:θ<Real.pi/2)(v w:Vel):
    llm q r θ v w=original q r θ v w:=by
  rw [metric_original Q P θ,llm_matches_reduced Q P θ0 θ1]

#print axioms delta_actual
#print axioms metric_original
#print axioms superstar_metric
end AdS5CFT4.Moduli.LLM.Superstar
